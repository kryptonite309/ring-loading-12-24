"""Two-process streaming replay; the checker never links to the LP searcher.
The manifest, *not* the LP frontier, is produced by the integer checker.
A fresh rerun is required to regenerate the transient leaf certificates.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from threading import BoundedSemaphore
from contextlib import nullcontext
from hashlib import sha256
import json, os, subprocess as sp, sys, time, random
from pathlib import Path
from emit import instrument
HERE=Path(__file__).resolve().parent
DEFAULT_SRC=HERE.parents[1]/'continuous'/'compact.cpp'
def require(ok,msg):
    if not ok:raise ValueError(msg)
def hashfile(p):return sha256(Path(p).read_bytes()).hexdigest()
def dump(p,entry):
    f=p.with_suffix('.next')
    f.write_text(json.dumps(entry,sort_keys=True,indent=2)+'\n')
    f.replace(p)

def build(src,home,n):
    cflags=['-std=c++20','-O3','-march=native','-Wall','-Wextra','-ffp-contract=off','-mprefer-vector-width=512','-DCOUNT='+str(n)]
    data=instrument(src)
    for target,code in [('producer',data),('checker',(HERE/'check.cpp').read_text())]:
        p=home/(target+'.cpp')
        p.write_text(code)
        sp.run(['g++',*cflags,p.name,'-o',target],cwd=home,check=True)
    return dict(compiler=sp.check_output(['g++','--version'],text=True).splitlines()[0],cflags=cflags,
                hashes={k:hashfile(home/k) for k in ('checker.cpp','producer.cpp','checker','producer')},
                inputs={k.name:hashfile(k) for k in (src, HERE/'check.cpp',HERE/'emit.py',HERE/'replay.py')})

def paired(home,cmd,check):
    with sp.Popen(cmd,stdout=sp.PIPE,cwd=home) as gen:
        try:
            with sp.Popen(check,stdin=gen.stdout,stdout=sp.PIPE,cwd=home,text=True) as consumer:
                gen.stdout.close()
                out,_=consumer.communicate()
            require(consumer.returncode==0,"checker rejected stream")
        finally:
            gen.stdout.close()
    require(gen.returncode==0,"producer aborted")
    return out.splitlines()

def record(row):
    a=row.split()
    require(len(a)==7 and a[0]=='OK','missing verified result')
    vals=[int(x) for x in a[2:]]
    require(all(x>=0 for x in vals),'bad counter')
    return (a[1],dict(zip(['branches','leaves','terms','max_depth','frontier'],vals)))

def run(args):
    n=args.n;depth=args.depth or 6
    home=args.home.resolve()
    require(0<depth<80 and 1<=args.workers<=32 and args.batch>=1,'settings')
    if not args.resume:home.mkdir(parents=True,exist_ok=False)
    started=time.monotonic()
    cfg=build(args.source,home,n)
    cfg.update(n=n,depth=depth,ratio="9/8",requires_lower_length=(n>8))
    meta=home/'setup.json'
    if args.resume:
        require(json.loads(meta.read_text())==cfg,'different build')
    else:dump(meta,cfg)
    cmd=['./producer','--num','45','--den','40','--slack','1','--strategy','1','--tie','0']
    if n>8:cmd+=['--contract']
    top=paired(home,cmd+['--split',str(depth),'advisory.txt'],['./checker','split',str(depth)])
    rootkey,root=record(top[-1])
    require(rootkey=='root' and root['frontier']==len(top)-1,'missing root or jobs')
    prefix={}
    for line in top[:-1]:
        f,key,words=line.split(' ',2)
        require(f=='F' and key not in prefix and len(key)==depth and len(words.split())==depth,'job format')
        prefix[key]=words
    require(list(prefix)==(home/'advisory.txt').read_text().splitlines(),'producer frontier differs')
    manifest=home/'manifest.txt'
    manifest.write_text(''.join(k+' '+prefix[k]+'\n' for k in prefix))
    mh=hashfile(manifest)
    binding=dict(root=root,manifest_sha256=mh,setup_sha256=hashfile(meta))
    if args.resume:require(json.loads((home/'root.json').read_text())==binding,'changed frontier')
    else:dump(home/'root.json',binding)
    saved=home/'verified.jsonl'
    done={}
    if args.resume:
        for ln in saved.read_text().splitlines():
            k,r=json.loads(ln)
            require(k not in done and k in prefix and r['frontier']==0,'invalid checkpoint')
            done[k]=r
    order=list(prefix)
    random.Random(987451).shuffle(order)
    jobs=[k for k in order if k not in done]
    if args.sample:jobs=jobs[:args.sample]
    print('m',n,'jobs',len(jobs),'of',len(prefix),'workers',args.workers,flush=True)

    limiter=BoundedSemaphore(args.reduced)
    def batch(i):
        selected=jobs[i:i+args.batch]
        keys=home/f'keys-{i}.tmp'
        sub=home/f'prefix-{i}.tmp'
        keys.write_text(''.join(k+'\n' for k in selected))
        sub.write_text(''.join(k+' '+prefix[k]+'\n' for k in selected))
        with (limiter if args.until and not args.until.is_file() else nullcontext()):
            lines=paired(home,cmd+['--batch',keys.name],['./checker','batch',sub.name])
        rows=[record(ln) for ln in lines]
        require([k for k,r in rows]==selected and all(r['frontier']==0 and r['leaves']>0 for k,r in rows),'batch not closed')
        keys.unlink();sub.unlink()
        return rows
    def outcome():
        ok=(set(done)==set(prefix))
        stats={k:root[k]+sum(d[k] for d in done.values()) for k in ('branches','leaves','terms')}
        stats.update(max_depth=max([root['max_depth']]+[d['max_depth'] for d in done.values()]))
        return dict(n=n,complete=ok,verified=len(done),required=len(prefix),**stats)
    last=0
    with ThreadPoolExecutor(max_workers=args.workers) as pool,saved.open('a') as journal:
        batches=iter(range(0,len(jobs),args.batch))
        futures=set()
        def fill():
            while len(futures)<2*args.workers:
                i=next(batches,None)
                if i is None:break
                futures.add(pool.submit(batch,i))
        fill()
        try:
            while futures:
                entry=next(as_completed(futures));futures.remove(entry);fill()
                for k,r in entry.result():
                    require(k not in done,'repeated key')
                    done[k]=r
                    journal.write(json.dumps([k,r],sort_keys=True,separators=(',',':'))+'\n')
                journal.flush()
                if time.monotonic()-last>=180:
                    last=time.monotonic()
                    os.fsync(journal.fileno())
                    print(outcome(),round(last-started,2),'s',flush=True)
        except BaseException:
            for item in futures:item.cancel()
            raise
    final=outcome()
    final.update(**binding,journal_sha256=hashfile(saved))
    dump(home/('replay.json' if final['complete'] else 'partial.json'),final)
    print(json.dumps(final),round(time.monotonic()-started,2),'s',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,choices=[12])
    p.add_argument('home',type=Path)
    p.add_argument('--source',type=Path,default=DEFAULT_SRC)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--batch',type=int,default=64)
    p.add_argument('--until',type=Path)
    p.add_argument('--reduced',type=int,default=4,choices=range(1,13))
    p.add_argument('--sample',type=int)
    p.add_argument('--depth',type=int)
    p.add_argument('--resume',action='store_true')
    run(p.parse_args())

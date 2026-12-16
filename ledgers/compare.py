"""Compare the four complete ledgers with the paper and the frozen supplement."""
from zipfile import ZipFile
from pathlib import Path
import sys, hashlib, io, json, csv, gzip, re

HERE=Path(__file__).resolve().parent
REF='c24417bb41e22e1c82090356f65535c2af6ddd690baab051913fc7a6dc23cc71'
def dig(b):return hashlib.sha256(b).hexdigest()
def need(x,*why):
    if not x: raise ValueError(*why)
def stored(name):return json.loads((HERE/name).read_bytes())


def ledger(n,meta,ids):
    raw=gzip.decompress((HERE/meta['ledger']).read_bytes())
    need(dig(raw)==meta['uncompressed_sha256'],'ledger identity',n)
    rows={}
    if n<12:
        for line in raw.splitlines():
            k,r=json.loads(line)
            need(k not in rows and r['frontier']==0,'duplicate or open',n,k)
            rows[k]=r
    else:
        groups=set()
        for z,k in zip(csv.DictReader(io.StringIO(raw.decode('ascii')),delimiter='\t'),ids,strict=True):
            need(z['id']==k and k not in rows,'order',n,k)
            groups.add(int(z['batch']))
            r={a:int(z[a]) for a in ('branches','leaves','terms','zero_constant_leaves','max_depth','bytes')}
            r.update(sha256=z['raw_sha256'],frontier=0)
            rows[k]=r
        need(groups==set(range(8512)),'batch coverage')
    need(set(ids)==rows.keys(),'ledger support',n)
    return rows


def pair_check(z,slice_base,config,rows):
    stream=hashlib.sha256()
    nread=0
    need(len(config['keys'])==2,'pair arity')
    with z.open(slice_base+'-pair.gz') as outer, gzip.GzipFile(fileobj=outer) as f:
        for k in config['keys']:
            left=rows[k]['bytes']
            part=hashlib.sha256()
            while left>0:
                data=f.read(min(left,2**20))
                need(data,'short slice')
                stream.update(data)
                part.update(data)
                left-=len(data)
                nread+=len(data)
            need(rows[k]['sha256']==part.hexdigest(),'individual slice',k)
        need(not f.read(1),'tail of pair')
    item=config['parts']['pair']
    need(item['bytes']==nread and stream.hexdigest()==item['stream_sha256'],'slice')
    return nread


def check_one(n,z,paper,meta):
    suffix=str(n)+('full' if n==11 else '')
    root='code/independent/'+('stream12/n12/' if n==12 else 'stream/n'+suffix+'/')
    gen='code/continuous/evidence/n'+str(n)+('-full' if n==11 else '')+'/'
    part='code/independent/slices/'+str(n)
    reported=json.loads(z.read(root+'replay.json'))
    arch=json.loads(z.read(part+'.json'))
    manifests=z.read(root+'manifest.txt')
    keys=[x.split()[0] for x in manifests.decode().splitlines()]
    need(keys==z.read(gen+'paths.txt').decode().splitlines(),'producer order',n)
    need(dig(manifests)==arch['manifest_sha256']==reported['manifest_sha256'],'manifest',n)
    top=meta['top']
    need(len(set(keys))==len(keys)==top['frontier']==reported['required']==reported['verified'],'coverage',n)
    need(reported['complete'] and all(reported['root'][x]==top[x] for x in reported['root']),'top',n)
    top_data=gzip.decompress(z.read(part+'-top.gz'))
    need(dig(top_data)==meta['top_sha256']==arch['parts']['top']['stream_sha256'],'root slice',n)
    rows=ledger(n,meta,keys)
    nread=pair_check(z,part,arch,rows)
    # Direct comparison with the archived checker, including term counts.
    seen=set()
    journal=z.read(root+'verified.jsonl')
    need(dig(journal)==reported['journal_sha256'],'archived checker',n)
    for line in journal.splitlines():
        k,item=json.loads(line)
        need(k not in seen and item['frontier']==0 and all(rows[k][x]==v for x,v in item.items()),'matcher',n,k)
        seen.add(k)
    need(seen==rows.keys(),'archived domains',n)
    # Compare the separate solver journal. The solver numbers the root at zero.
    seen=set()
    gen_records=z.read(gen+('closed.tsv' if n==12 else 'completed.jsonl'))
    for line in gen_records.splitlines():
        if n==12:
            k,b,l,_,_,d,_=line.decode('ascii').split()
        else:
            sol=json.loads(line)
            k,b,l,d=sol['part'],sol['nodes'],sol['leaves'],sol['depth']
        new=rows[k]
        need(k not in seen and len(k)==top['max_depth'],'identity',n,k)
        need((int(b),int(l),int(d)+1)==(new['branches'],new['leaves'],new['max_depth']),'solver',n,k)
        need(0<=new['zero_constant_leaves']<=new['leaves']<=new['terms'] and
             new['bytes']>0 and re.fullmatch('[0-9a-f]{64}',new['sha256']),'fields',n,k)
        seen.add(k)
    need(seen==rows.keys(),'solver domain',n)
    counts=['branches','leaves','terms']
    total={x:top[x]+sum(r[x] for r in rows.values()) for x in counts+['zero_constant_leaves']}
    total['max_depth']=max(top['max_depth'],max(r['max_depth'] for r in rows.values()))
    stream_bytes=len(top_data)+sum(r['bytes'] for r in rows.values())
    need(all(total[x]==reported[x] for x in counts+['max_depth']),'replay totals',n)
    need(total==meta['totals'] and meta['stream_bytes']==stream_bytes,'new totals',n)
    target={9:'11/10',10:'11/10',11:'11/10',12:'45/40'}[n]
    end='&'+'&'.join(str(total[x]) for x in counts)+r'\\'
    hits=[s for s in paper if s.startswith(f'{n}&$'+target+'$&') and s.endswith(end)]
    need(len(hits)==1,'table and root',n)
    return dict(prefixes=len(keys),source_ledger_sha256=meta['uncompressed_sha256'],
                old_checker_sha256=dig(journal),old_solver_sha256=dig(gen_records),
                root_sha256=dig(top_data),matched_sample_bytes=nread,
                manifest_sha256=dig(manifests),table_row=hits[0],stream_bytes=stream_bytes,counts=total)


def run(package,orders=(9,10,11,12)):
    with package.open('rb') as f:
        need(hashlib.file_digest(f,'sha256').hexdigest()==REF,'pinned archive')
    out={}
    tex=(HERE.parent/'paper/paper.tex').read_bytes()
    paper=tex.decode().replace(r'\,','').splitlines()
    with ZipFile(package) as z:
        for n in orders:
            out[str(n)]=check_one(n,z,paper,stored('run-'+str(n)+'.json'))
    return dict(supplement_sha256=REF,manuscript_sha256=dig(tex),orders=out,count=sum(v['prefixes'] for v in out.values()),
        scope='Prefix ledgers, solver and checker counts, table, stored top and two archived streams per order. No new reconstruction in this comparison.')


if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('python -I -B compare.py PATH_TO_SUPPLEMENT_ZIP')
    result=run(Path(sys.argv[1]))
    need(result==stored('crosswalk.json'),'saved result')
    print('PASS',result['count'],'prefixes, four archived roots and eight archived subtrees')

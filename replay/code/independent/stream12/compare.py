"""Cross-check all shards of an internally and externally verified run."""
import json, argparse
from hashlib import sha256
from pathlib import Path
def digest(p):return sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def need(ok): 
    if not ok:raise ValueError('run mismatch or incomplete')
def compare(orig,check):
    proof=read(orig/'proof.json'); replay=read(check/'replay.json')
    need(replay['complete'] and replay['verified']==replay['required'])
    need(proof['m']==replay['n']==12 and proof['target']=='45/40' and proof['slack']==1 and proof['contraction']==1)
    need(proof['source_sha256']==digest(orig/'compact.cpp')==read(check/'setup.json')['inputs']['compact.cpp'])
    need(proof['paths_sha256']==digest(orig/'paths.txt'))
    for k,f in [('journal','verified.jsonl'),('setup','setup.json'),('manifest','manifest.txt')]:
        need(digest(check/f)==replay[k+'_sha256'])
    lines=(orig/'paths.txt').read_text().splitlines()
    need(len(lines)==len(set(lines))==replay['verified'])
    need(lines==[t.split()[0] for t in (check/'manifest.txt').read_text().splitlines()])
    a={};b={}
    ordered={}
    for s in (orig/'closed.tsv').read_text().splitlines():
        k,*vals=s.split()
        need(k not in a and len(vals)==6 and len(k)==6)
        a[k]=dict(zip(('nodes','leaves','add','pivots','depth','rows'),map(int,vals)))
        need(min(a[k].values())>=0 and 6<=a[k]['depth']<80 and a[k]['rows']<=1152)
        ordered[k]=s+'\n'
    need(proof['shard_sha256']==sha256(''.join(ordered[k] for k in sorted(ordered)).encode('ascii')).hexdigest())
    need(proof['root']==read(orig/'top.json') and proof['shards']==len(lines))
    need(proof['split_depth']==read(check/'setup.json')['depth']==6)
    need(read(check/'setup.json')['ratio']=='9/8' and len(lines)==replay['root']['frontier'])
    need(read(check/'root.json')=={k:replay[k] for k in ('root','manifest_sha256','setup_sha256')})
    for s in (check/'verified.jsonl').read_text().splitlines():
        k,r=json.loads(s)
        need(k not in b and r['frontier']==0)
        b[k]=r
    need(set(a)==set(b)==set(lines))
    a['top']=proof['root'];b['top']=replay['root']
    for k in a:
        need(a[k]['nodes']==b[k]['branches'] and a[k]['leaves']==b[k]['leaves'])
        if k!='top':need(a[k]['depth']+1==b[k]['max_depth'])
    for p,q in [('nodes','branches'),('leaves','leaves')]:
        need(sum(t[p] for t in a.values())==proof[p]==replay[q])
    need(sum(t['terms'] for t in b.values())==replay['terms'])
    need(max(d["max_depth"] for d in b.values())==replay["max_depth"]==proof["depth"]+1)
    return {k:replay[k] for k in ('n','branches','leaves','terms','max_depth','verified','manifest_sha256')}|dict(
        source=proof['source_sha256'],tree_agrees_on_every_prefix=True,
        internal=digest(orig/'proof.json'),stream=digest(check/'replay.json'))
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("internal",type=Path)
    p.add_argument("stream",type=Path)
    a=p.parse_args()
    print(json.dumps(compare(a.internal,a.stream),indent=2))

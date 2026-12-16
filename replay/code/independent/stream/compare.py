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
    need(proof['m']==replay['n'] and proof['target']=='11/10')
    need(proof['source_sha256']==digest(orig/'search.cpp')==read(check/'setup.json')['inputs']['search.cpp'])
    need(proof['paths_sha256']==digest(orig/'paths.txt'))
    for k,f in [('journal','verified.jsonl'),('setup','setup.json'),('manifest','manifest.txt')]:
        need(digest(check/f)==replay[k+'_sha256'])
    lines=(orig/'paths.txt').read_text().splitlines()
    need(len(lines)==len(set(lines))==replay['verified'])
    need(lines==[t.split()[0] for t in (check/'manifest.txt').read_text().splitlines()])
    a={};b={}
    for s in (orig/'completed.jsonl').read_text().splitlines():
        r=json.loads(s);k=r['part']
        need(r['completed']==2 and k not in a and r['m']==proof['m'] and r['target']==proof['target'])
        a[k]=r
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
    return {k:replay[k] for k in ('n','branches','leaves','terms','max_depth','verified','manifest_sha256')}|dict(
        source=proof['source_sha256'],tree_agrees_on_every_prefix=True,
        internal=digest(orig/'proof.json'),stream=digest(check/'replay.json'))
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("internal",type=Path)
    p.add_argument("stream",type=Path)
    a=p.parse_args()
    print(json.dumps(compare(a.internal,a.stream),indent=2))

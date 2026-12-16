"""Independent necessary conditions on the shape of the recorded proof trees.

No solver or proof reader is imported. A successful check is not a substitute
for validating inequalities in all leaves. Python 3.10+.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

BASE=Path(__file__).resolve().parent
SPLITS={8:3,9:4,10:4,11:5,12:6}
JOBS={8:192,9:1083,10:2367,11:17570,12:203538}


def need(v,why):
    if not v:raise ValueError(why)


def load(p):
    return json.loads(p.read_bytes())


@lru_cache(None)
def degree(m,w):
    # The last comparison uses the opposite of the first bit.
    need(0<=w<2**m,'word')
    b=f"{w:0{m}b}"
    d=sum(x!=y for x,y in zip(b,b[1:]))+(b[0]==b[-1])
    need(d%2==1 and 3<=d<=m,'branch degree')
    return d


def insert(t,m,key,words):
    need(len(key)==len(words)==SPLITS[m],'frontier depth')
    for j,w in enumerate(words):
        fan=degree(m,w)
        pick=int(key[j],16)
        need(pick<fan,'edge out of range')
        row=t.setdefault(key[:j],[w,0])
        need(w==row[0],'branch word disagreement')
        if j==len(words)-1:
            need(not (row[1]>>pick)&1,'duplicate terminal edge')
        row[1]|=1<<pick


def capacity(a,d):
    return (a**d-1)//(a-1)


def forest(b,l,roots,bound):
    # L - roots is the sum of (outdegree - 1) over internal vertices.
    need(b>=0 and l>=roots and (not b or roots>0),'negative count')
    need((l-roots)%2==0,'leaf parity')
    need(2*b<=l-roots<=(bound-1)*b,'leaf range')


def top(m,ar,t,root):
    depth=SPLITS[m]
    fan=Counter()
    missing=Counter()
    for k,(w,bits) in t.items():
        a=degree(m,w)
        fan[a]+=1
        missing[len(k)+1]+=a-bits.bit_count()
    early=sum(missing.values())
    hidden=root['branches']-len(t)
    need(root['max_depth']==depth and root['frontier']==JOBS[m],'delegation')
    need(1+sum((i-1)*c for i,c in fan.items())==early+JOBS[m],'trie identity')
    forest(hidden,root['leaves'],early,ar)
    need(hidden<=sum(c*capacity(ar,depth-d) for d,c in missing.items()),'early capacity')
    return dict(visible_branch_words=len(t),degrees=dict(sorted(fan.items())),
                earlier_children_by_depth=dict(sorted(missing.items())),hidden_branches=hidden)


def check_part(m,a,key,x):
    need(set(x)=={'branches','leaves','terms','max_depth','frontier'} and
         all(type(i) is int and i>=0 for i in x.values()),'counters')
    need(x['frontier']==0,'incomplete')
    b,l,h=x['branches'],x['leaves'],x['max_depth']-len(key)
    need(0<=h<=80-len(key),'depth')
    forest(b,l,1,a)
    need(h<=b<=capacity(a,h),'depth capacity')
    need(l<=x['terms']<=(2*m+1)*l,'weights')


def controls(m,a):
    trials=[]
    def reject(tag,f):
        try:f()
        except ValueError as err:
            need(str(err)==tag,'wrong rejection')
            trials.append(tag)
        else: raise ValueError('accepted '+tag)
    k='0'*SPLITS[m]
    w=[2]*len(k)
    t={}
    insert(t,m,k,w)
    reject('word',lambda:degree(m,2**m))
    reject('branch degree',lambda:degree(m,0))
    reject('edge out of range',lambda:insert({},m,'3'+k[1:],w))
    reject('branch word disagreement',lambda:insert(t,m,k,[4]+w[1:]))
    reject('duplicate terminal edge',lambda:insert(t,m,k,w))
    x=dict(branches=1,leaves=3,max_depth=len(k)+1,terms=3,frontier=0)
    check_part(m,a,k,x)
    for tag,change in [('leaf parity',dict(leaves=4)),('leaf range',dict(leaves=1)),
                       ('depth capacity',dict(max_depth=len(k))),('weights',dict(terms=2)),
                       ('incomplete',dict(frontier=1))]:
        reject(tag,lambda:check_part(m,a,k,x|change))
    return trials


def inspect(m):
    ar=m-(m%2==0)
    group='stream12' if m==12 else 'stream'
    directory='n11full' if m==11 else 'n'+str(m)
    d=BASE/group/directory
    checks=controls(m,ar)
    replay=load(d/'replay.json')
    root=load(d/'root.json')['root']
    need(replay['root']==root and replay['complete'],'root')
    manifest=(d/'manifest.txt').read_bytes()
    journal=(d/'verified.jsonl').read_bytes()
    need(sha256(manifest).hexdigest()==replay['manifest_sha256'] and
         sha256(journal).hexdigest()==replay['journal_sha256'],'digests')
    t,keys={},set()
    prev=''
    for line in manifest.decode('ascii').splitlines():
        key,*words=line.split()
        need(prev<key and key==key.lower(),'prefix order')
        prev=key
        insert(t,m,key,list(map(int,words)))
        keys.add(key)
    need(len(keys)==JOBS[m]==replay['verified']==replay['required'],'jobs')
    summary=top(m,ar,t,root)
    counts={k:root[k] for k in ['branches','leaves','terms']}
    need(counts['leaves']<=counts['terms']<=(2*m+1)*counts['leaves'],'initial weight range')
    heights=Counter()
    for line in journal.splitlines():
        key,x=json.loads(line)
        need(key in keys,'unlisted or duplicate key')
        keys.remove(key)
        check_part(m,ar,key,x)
        heights[x['max_depth']]+=1
        for k in counts:counts[k]+=x[k]
    need(not keys and all(replay[k]==v for k,v in counts.items()),'accounting')
    need(max(heights)==replay['max_depth'],'height')
    forest(counts['branches'],counts['leaves'],1,ar)
    return dict(length=m,shards=JOBS[m],top=summary,heights=dict(sorted(heights.items())),
                totals=counts,rejected_controls=checks)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--last',type=int,choices=range(8,13),default=12)
    args=a.parse_args()
    results=[inspect(n) for n in range(8,args.last+1)]
    print(json.dumps(dict(status='PASS',trees=results,
        scope='Consistency only. This audit does not validate the actual leaf inequalities.',
        checked_jobs=sum(x['shards'] for x in results),
        rejected=sum(len(x['rejected_controls']) for x in results)),indent=2))

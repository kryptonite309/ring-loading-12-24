"""Exact integer checks for ring loading. All pairs are numerators."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from collections import Counter

DAEUBEL16 = [(4,4),(5,11),(12,2),(8,8),(2,12),(11,5)]*2


def mirror(a,b,h):
    return ([(a,a)]+h+[(b,b)]+[(v,u) for u,v in reversed(h)])*2


def path(word,s):
    z=[uv[b] if b else -uv[0] for b,uv in zip(s,word)]
    total=sum(z)
    l=[-total]
    for delta in z:
        l.append(l[-1]+2*delta)
    assert l[-1]==total
    return l


def active(word,cap):
    """All complete assignments with score <=cap, using a necessary prefix test."""
    n=len(word)
    s=[0]*n
    def visit(i,p,lo,hi):
        if i==n:
            value=max(2*hi-p,p-2*lo)
            if value<=cap:
                yield tuple(s), value
            return
        for b,z in enumerate((-word[i][0],word[i][1])):
            s[i]=b
            r=p+z
            l,h=min(r,lo),max(r,hi)
            if h-l<=cap:
                yield from visit(i+1,r,l,h)
    yield from visit(0,0,0,0)


def all_scores(word):
    for s in product(range(2),repeat=len(word)):
        yield s,max(map(abs,path(word,s)[1:]))


def exact(q,word):
    assert word and all(min(u,v)>=0 and u+v<=q for u,v in word)
    bound=2*q
    while not (scores:=list(active(word,bound))):
        bound*=2
    value=min(v for s,v in scores)
    return Fraction(value,q),[s for s,v in scores if v==value]


def show(q,word,full=False):
    value,assignments=exact(q,word)
    print(f'q={q} m={len(word)} A={value} minimizers={len(assignments)}')
    if full:
        expected=dict(all_scores(word))
        assert min(expected.values())==q*value
        assert {s for s,v in expected.items() if v==q*value}==set(assignments)
        print('Full enumeration',Counter(expected.values()))
    for s in assignments:
        cuts=[(i if x>0 else -i) for i,x in enumerate(path(word,s)) if i and abs(x)==q*value]
        print(''.join(map(str,s)),cuts)


def parse(line):
    q,bound,k,a,b,*flat=map(int,line.split())
    assert len(flat)==2*k
    return q,mirror(a,b,list(zip(flat[::2],flat[1::2])))


if __name__=='__main__':
    cli=ArgumentParser()
    cli.add_argument('--mirror-file')
    cli.add_argument('--full',action='store_true')
    cli.add_argument('--word',type=int,nargs='+')
    args=cli.parse_args()
    if args.mirror_file:
        with open(args.mirror_file) as f:
            for line in f:
                show(*parse(line),args.full)
    elif args.word:
        assert len(args.word)%2
        show(args.word[0],list(zip(args.word[1::2],args.word[2::2])),args.full)
    else:
        show(16,DAEUBEL16,args.full)


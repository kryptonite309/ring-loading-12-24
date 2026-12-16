"""Independent finite checks for blocks.md, using only Python's standard library."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from verify import DAEUBEL16,all_scores,active

P=[(4,4),(5,11),(12,2)]
Q=[(8,8),(2,12),(11,5)]
V=Q[:2]
I=set(range(-8,9))


def swap(W):
    return [(v,u) for u,v in W]


def Y(t):
    return [(t,16-t),(14-t,t)]


def step(S,W):
    for u,v in W:
        S={b for x in S for b in (x-u,x+v) if b in I}
    return S


def table():
    def rr(a,b):
        return set(range(a,b+1))
    left,right=rr(-8,-5),rr(5,8)
    rows=[
        (left,rr(-6,-4),right),
        (right,rr(-2,1),left),
        ({0},{-5,-1,1},left|right),
        (rr(-4,-1),rr(-8,0)|right,left|rr(0,8)),
        (rr(1,4),rr(-6,5),rr(-8,0)|right)]
    assert sum(len(s) for s,u,v in rows)==17 and set.union(*(s for s,u,v in rows))==I
    def rank(x):
        return 0 if abs(x)>=5 else 1 if not x else 2
    for S,U,E in rows:
        assert step(S,P)<=U
        for x in U:
            possible={x-14,x,x+16}
            if x<=-6:
                possible.add(x+2)
            else:
                assert min(x+16-t for t in (1,2))>=9
            assert possible&I<=U
        assert step(U,Q)<=E
        for x in S:
            for y in E:
                assert rank(y)<rank(x) or (rank(y)==rank(x) and x*y<0)
        assert any(S1=={-x for x in S} and E1=={-y for y in E}
                   and {-x for x in step(U,V)}<=U1 for S1,U1,E1 in rows)
    print('table and reflected exits verified')


def matching():
    paths=[[0,-4,7,9,1,-1,4],[0,4,-1,1,9,7,-4],[4,8,3,5,-3,-5,0],[-4,-8,3,5,-3,-5,0]]
    for path in paths:
        assert max(map(abs,path))<=9
        for a,b,(u,v) in zip(path,path[1:],P+Q):
            assert b-a in (-u,v)
        for t in (1,2):
            assert -9<=path[3]-t<=9
    assert {(p[0],p[-1]) for p in paths}=={(0,4),(4,0),(0,-4),(-4,0)}
    for t in (1,2):
        [(a,b),(c,d)]=Y(t)
        assert (-a-c,-a+d,b-c,b+d)==(-14,0,2,16)
    f={9:4,1:-4,5:0}
    for x in f:
        assert min(x-8,x-10)>=-9 and -f[10-x]==f[x]
    print('four matching paths and endpoint inequalities verified')


def block(ts,inv):
    tail=Q
    for t in reversed(ts):
        tail=V+swap(tail) if t is None else Y(t)+tail
    w=P+tail
    return swap(w) if inv else w


def tests():
    assert (P+Q)*2==DAEUBEL16 and sum(u for u,v in P+Q)==42
    n=0
    for ta,tb in [([],[]),([1],[]),([F(4,3)],[F(7,4)]),([F(6,5),2,1],[F(8,7)]),
                  ([None],[]),([None,None],[None]),([F(7,5),None,1],[None,F(13,9)])]:
        scale=lcm(*(F(t).denominator for t in ta+tb if t is not None))
        for left,right in product((False,True),repeat=2):
            w=block(ta,left)+block(tb,right)
            for (a,b),(c,d) in zip(w,w[1:]+w[:1]):
                assert min(a,b)>=1 and a+b+c+d>=24 and abs(a+b-c-d)>=2
                if all(t is None for t in ta+tb):
                    assert min(a,b)>=2 and min(abs(z+y) for z in (-a,b) for y in (-c,d))>=1
            v=[(int(scale*u),int(scale*z)) for u,z in w]
            goal=18*scale
            if len(w)<=16:
                assert min(r for _,r in all_scores(v))==goal
            else:
                assert min(r for _,r in active(v,goal))==goal
            n+=1
    print('finite instances verified',n)


if __name__=='__main__':
    table()
    matching()
    tests()


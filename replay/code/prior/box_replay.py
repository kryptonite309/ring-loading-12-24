"""A finite-cell proof of the real seven-split equality set.

Uses disjoint bisection of integer coordinate domains and direct all-word
masks. No calls to boxcover.py, no imported output, no memoized cover.
An integer of parity sum(WIDTH)//2 - TARGET labels itself. Each integer
of the other parity labels the open interval between its two neighbors.
"""
from collections import Counter
from itertools import accumulate, product
import json

WIDTH=(8,12,18,14,18,10,18)
TARGET=19
FULL=(1<<128)-1


def check(flag,*msg):
    if not flag:
        raise ValueError(msg)


def bits(mask):
    while mask:
        t=mask & -mask
        yield t.bit_length()-1
        mask^=t


def centers(WIDTH):
    # Coordinate i refers to the cut *before* item i.
    rows=[]
    for signs in product([-1,1],repeat=7):
        step=[sign*(d//2) for sign,d in zip(signs,WIDTH)]
        total=sum(step)
        path=list(accumulate(step,initial=0))
        y=[2*s-total for s in path]
        check(y[0]==-y[-1] and all((v-sum(WIDTH)//2)%2==0 for v in y))
        rows.append(y[:-1])
    return rows

def interval(lo,hi):
    return ((1<<(hi+1))-1)^((1<<lo)-1)


def extreme(A):
    return (A&-A).bit_length()-1,A.bit_length()-1


def solutions(WIDTH=WIDTH,TARGET=TARGET):
    check(len(WIDTH)==7 and all(d%2==0 for d in WIDTH) and TARGET%2==1)
    R=sum(WIDTH)//2-TARGET
    N=2*R+1
    ALL=(1<<N)-1
    Y=centers(WIDTH)
    HIT=[[sum(1<<j for j,y in enumerate(Y) if abs(x-y[i])>=TARGET)
          for x in range(-R,R+1)] for i in range(7)]
    ALLOW=[[sum(1<<k for k in range(N) if HIT[i][k]>>j & 1)
            for j in range(128)] for i in range(7)]


    def reach(A,margin,reverse):
        # A relaxation is enough for propagation. At a singleton it is exact.
        lo,hi=extreme(A)
        if reverse:
            lo,hi=N-1-hi,N-1-lo
        return interval(max(0,lo-margin),min(N-1,hi+margin))


    def propagate(domain):
        while True:
            old=domain[:]
            for i,d in enumerate(WIDTH):
                j=(i+1)%7
                domain[j] &= reach(domain[i],d-2,j==0)
                if not domain[j]:
                    return False
                domain[i] &= reach(domain[j],d-2,j==0)
                if not domain[i]:
                    return False
            # The largest absolute discrepancy on any coordinate domain
            # occurs at a min or max. "possible" is a mask over 128 words.
            possible=[]
            for i,A in enumerate(domain):
                lo,hi=extreme(A)
                possible.append(HIT[i][lo] | HIT[i][hi])
            seen=multi=0
            for m in possible:
                multi |= seen & m
                seen |= m
            if seen!=FULL:
                return False
            # If a word can reach the threshold at only one coordinate, all
            # values at that coordinate must meet its inequality.
            for i,m in enumerate(possible):
                for j in bits(m&~multi):
                    domain[i] &= ALLOW[i][j]
                    if not domain[i]:
                        return False
            if old==domain:
                return True


    pending=[[ALL]*7]
    counts=Counter()
    found=set()
    while pending:
        dom=pending.pop()
        counts["domains"]+=1
        if not propagate(dom):
            counts["excluded"]+=1
            continue
        k=max(range(7),key=lambda i:dom[i].bit_count())
        lo,hi=extreme(dom[k])
        if lo==hi:
            coord=tuple(extreme(a)[0]-R for a in dom)
            check(coord not in found and all(
                abs(x-z)<=d-2 for x,z,d in zip(coord,coord[1:]+(-coord[0],),WIDTH)))
            check(min(max(abs(x-z) for x,z in zip(coord,row)) for row in Y)==TARGET)
            found.add(coord)
            counts["solutions"]+=1
            continue
        split=(1<<((lo+hi)//2+1))-1
        a,b=dom[:],dom[:]
        a[k]&=split
        b[k]&=~split
        check(a[k] and b[k] and not a[k]&b[k] and a[k]|b[k]==dom[k])
        counts["bisections"]+=1
        pending.extend([a,b])
    return found,dict(counts)


def predicted():
    # All integer representatives of the six claimed real boxes.
    base={(6,j,-2,k,0,-4,-4) for j in range(2,7) for k in range(-2,1)}
    base.update((6,2,-6,k,-8,-4,-4) for k in range(-2,1))
    base.update((6,6,-2,k,0,-8,-4) for k in range(-12,-9))
    return base | {tuple(-u for u in t) for t in base}


def direct(x,WIDTH=WIDTH,TARGET=TARGET):
    # Return twice the split pairs. At odd coordinates the midpoint is
    # simply a representative, not a restriction on the real-valued split.
    dif=[b-a for a,b in zip(x,x[1:]+(-x[0],))]
    pairs=[(d+e,d-e) for d,e in zip(WIDTH,dif)]
    check(all(min(a,b)>=2 for a,b in pairs))
    values=Counter()
    for signs in product((0,1),repeat=7):
        path=list(accumulate((b if s else -a for s,(a,b) in zip(signs,pairs)),initial=0))
        values[max(abs(2*t-path[-1]) for t in path)]+=1
    check(min(values)==2*TARGET)
    return [x,values[2*TARGET]]


def classify(x):
    z=tuple(-a for a in x) if x[0]<0 else x
    check(z[0]==6)
    a,b=z[1],z[3]
    if z[2]==-6:
        return ("short_segment",15+int(b==-2)+2*int(b==0))
    if z[5]==-8:
        return ("other_segment",16+2*int(b==-12)+int(b==-10))
    return ("rectangle",15+int(a in (2,6))+int(b==-2)+2*int(b==0))


def coordinates(u,v):
    # Public data: reverse, move the first two pairs to the end with
    # swapped sides, and apply a global swap to make x_0 positive.
    z=list(zip(u,v))[::-1]
    canonical=[(b,a) for a,b in z[2:]]+z[:2]
    check(tuple(a+b for a,b in canonical)==WIDTH)
    step=[a-b for a,b in canonical]
    x=tuple(accumulate(step,initial=-sum(step)//2))[:-1]
    check(x in predicted() and x[0]==6)
    return x


def second_fixed():
    reports=[]
    for widths in [(2,20,12,20,8,16,20),(8,20,12,20,10,14,20),(8,20,14,20,12,16,20)]:
        found,counts=solutions(widths,21)
        if widths[0]==2:
            expected={(8,8,2,10,6,6,6):19,(8,8,18,10,14,14,6):19}
        elif widths[2]==12:
            expected={(5,5,1,3,3,t,-11):13+int(t!=-2) for t in range(-3,0)}
        else:
            expected={(8,8,14,10,s,t,0):11+int(s!=11)+int(t in (8,12))
                      for s,t in product(range(10,13),range(8,13))}
        expected.update({tuple(-a for a in x):n for x,n in expected.items()})
        check(found==set(expected),widths,found^set(expected))
        data=[direct(x,widths,21) for x in sorted(found)]
        check(all(expected[x]==n for x,n in data))
        R=sum(widths)//2-21
        for x in found:
            for a,b,d in zip(x,x[1:]+(-x[0],),widths):
                check(abs(a-b)+(a-R)%2+(b-R)%2<=d-2)
        reports.append({"widths":widths,"target":21,"half_range":R,"counts":counts,
            "cell_dimensions":dict(Counter(sum((z-R)%2 for z in x) for x in found)),
            "cells_by_optimal_count":dict(Counter(n for x,n in data)),
            "integer_representative_and_optimal_signings":data})
    return reports



def main():
    found,counts=solutions()
    check(found==predicted(),found^predicted())
    # Verify that every point of each *real* box obeys the difference
    # constraints: the maximum of each signed difference is at a corner.
    for x in found:
        for a,b,d in zip(x,x[1:]+(-x[0],),WIDTH):
            check(abs(a-b)+abs(a)%2+abs(b)%2<=d-2)
    origin={"figure_8a":coordinates([13,2,13,10,4,8,7],[5,12,5,2,4,10,3]),
            "table_2":coordinates([7,11,6,10,6,8,5],[11,3,12,2,2,10,5])}
    data=[direct(x) for x in sorted(found)]
    check(all(classify(x)[1]==n for x,n in data))
    check(all(classify(x)[1]==17 for x in origin.values()))
    return {"widths":WIDTH,"target":TARGET,"half_range":sum(WIDTH)//2-TARGET,"counts":counts,
            "source_coordinates":origin,"second_order_fixed_width_vectors":second_fixed(),
            "cell_dimensions":dict(Counter(sum(z%2 for z in x) for x in found)),
            "cells_by_optimal_count":dict(Counter(n for x,n in data)),
            "integer_representative_and_optimal_signings":data}


if __name__=="__main__":
    print(json.dumps(main(),indent=2))

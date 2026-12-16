"""Additional certificate for the second pattern, with all sign counts."""
import gzip,json,sys
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction
from rankcheck import need,verify
HERE=Path(__file__).resolve().parent
S='0424134'
def direct(widths,u,P,Q):
    v=[d-a for a,d in zip(u,widths)]
    scores=Counter()
    for steps in product(*[(-a,b) for a,b in zip(u,v)]):
        s=sum(steps);z=abs(s)
        for step in steps:
            s-=2*step
            z=max(z,abs(s))
        scores[z]+=1
    need(min(scores)==P and max(widths)==Q)
    return dict(widths=widths,down=u,up=v,peak=min(scores),gap=str(Fraction(P,Q)),
                optima=scores[P],histogram=dict(sorted(scores.items())))
def main():
    data=gzip.decompress((HERE/'second.gz').read_bytes())
    proof=verify(S,iter(data),end=True,p=21,q=20)
    return dict(order=S,upper='21/20',proof=proof,
           witnesses={'0243414':direct([8,12,18,14,18,10,18],[4,2,4,13,5,7,8],19,18),
                      S:direct([2,20,12,20,8,16,20],[1,15,2,12,4,4,3],21,20)})
def create():
    import subprocess as sp,tempfile
    from rankmake import source
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        (root/'rank.cpp').write_text(source())
        sp.run(['g++','-std=c++20','-O3','-ffp-contract=off','-DCOUNT=7',
                'rank.cpp','-o','rank'],cwd=d,check=True)
        raw=sp.check_output(['./rank','--order',S,'--num','21','--den','20'],cwd=d)
        verify(S,iter(raw),end=True,p=21,q=20)
        with (HERE/'second.gz').open('xb') as f:f.write(gzip.compress(raw,mtime=0))
if __name__=='__main__':
    if sys.argv[1:]==['--make']:create()
    print(json.dumps(main(),indent=2))

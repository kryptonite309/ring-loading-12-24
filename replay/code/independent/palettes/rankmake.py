"""Regenerate the seven-position width classification with the LP proposer.
The separate verifier rankcheck.py has no dependence on this driver.
"""
from pathlib import Path
import gzip, subprocess as sp, sys, tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'stream'))
from emit import instrument
from rankcheck import orders,survivors,verify

def source():
    text=instrument(HERE.parents[1]/'continuous'/'search.cpp')
    def sub(old,new):
        nonlocal text
        if text.count(old)!=1:raise ValueError(old)
        text=text.replace(old,new)
    sub('int numerator=11, denominator=10;','int numerator=1, denominator=1; string schedule;')
    sub('if((fixed_widths>>i)&1)r.a[0]=0;', 'r.a[0]=0;')
    start=text.index('            if(fixed_widths>>i&1){')
    stop=text.index('        for(const auto& w:words)if(w.size==1){',start)
    text=text[:start]+"""        }
        for(int x=0;x<3;x++){
            Raw r; r.demand(int(schedule.find(char('0'+x))),1);
            r.demand(int(schedule.find(char('1'+x))),-1); r.a[0]=0;
            if(!add(f,r))return false;
        }
"""+text[stop:]
    sub('else if(arg=="--tie")', '''else if(arg=="--order"){
            schedule=argv[++i];assert(schedule.size()==7);
            for(int j=0;j<7;j++)if(schedule[j]=='4')fixed_widths|=1<<j;
            contract=true;anchored=1;strategy=1;
        }
        else if(arg=="--tie")''')
    return text
def make():
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        (root/'rank.cpp').write_text(source())
        sp.run(['g++','-std=c++20','-O3','-ffp-contract=off','-DCOUNT=7',
                'rank.cpp','-o','rank'],cwd=root,check=True)
        bundle=bytearray()
        for order in orders():
            if order in survivors: continue
            proof=sp.check_output(['./rank','--order',order],cwd=root)
            counts=verify(order,iter(proof),end=True)
            print(order,counts,len(proof),flush=True)
            bundle+=proof
        with (HERE/'ranks.gz').open('xb') as f:
            f.write(gzip.compress(bytes(bundle),mtime=0))
if __name__=='__main__':make()

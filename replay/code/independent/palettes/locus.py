"""Check the three possible width profiles of the second seven-position class.
No optimizer required for replay. All deviations are strict, while the
threshold and the competing turn comparisons admit ties.
"""
from pathlib import Path
from rankcheck import need,verify
import gzip,hashlib,json,sys
HERE=Path(__file__).resolve().parent
order='0424134'
profiles=[(2,8,12,16),(8,10,12,14),(8,12,14,16)]
def cases():
    def walk(here,choices,fixed):
        k=len(here)
        if k==4:
            need(len(choices)==1 and choices[0]==here)
            return
        possible=sorted(set(c[k] for c in choices))
        for low,high in zip([None]+possible,possible+[None]):
            extra=[]
            if low is not None:extra.append((k,-1,low,True))
            if high is not None:extra.append((k,1,high,True))
            yield fixed+extra
        for v in possible:
            eq=[(k,-1,v,False),(k,1,v,False)]
            yield from walk(here+(v,),[c for c in choices if c[k]==v],fixed+eq)
    return list(walk((),profiles,[]))

def check():
    b=gzip.decompress((HERE/'locus.gz').read_bytes())
    it=iter(b)
    rows=[verify(order,it,p=21,q=20,closed_rows=part) for part in cases()]
    need(len(rows)==20 and next(it,None) is None)
    return dict(order=order,raw_sha256=hashlib.sha256(b).hexdigest(),profiles=profiles,
                tests=cases(),rows=rows,totals={k:sum(t[k] for t in rows) for k in rows[0]})

def source():
    from unique import source as base
    code=base().replace('int pos=0, dir=1;','int pos=0, dir=1; string bounds;')
    code=code.replace('else if(arg=="--pos")','else if(arg=="--bounds")bounds=argv[++i]; else if(arg=="--pos")')
    start=code.index('            Raw r((8+2*pos)*dir);')
    stop=code.index('        for(const auto& w:words)if(w.size==1){',start)
    return code[:start]+'''            istringstream in(bounds);
            int rank,sign,value,strict;
            while(in>>rank>>sign>>value>>strict){
                Raw r(value*sign);r.a[0]=strict;
                r.demand(int(schedule.find(char('0'+rank))),sign);
                if(!add(f,r))return false;
            }
            assert(in.eof());
        }
'''+code[stop:]
def make():
    import tempfile,subprocess as sp
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        (root/'solver.cpp').write_text(source())
        sp.run(['g++','-std=c++20','-O3','-ffp-contract=off','-DCOUNT=7',
                'solver.cpp','-o','solver'],cwd=d,check=True)
        bundle=bytearray()
        for index,rows in enumerate(cases()):
            key=" ".join(str(int(v)) for row in rows for v in row)
            raw=sp.check_output(['./solver','--order',order,'--num','21','--den','20',
                                 '--bounds',key],cwd=d)
            print(index,verify(order,iter(raw),end=True,p=21,q=20,closed_rows=rows),
                  file=sys.stderr,flush=True)
            bundle+=raw
        with (HERE/'locus.gz').open('xb') as f:
            f.write(gzip.compress(bytes(bundle),mtime=0))
if __name__=='__main__':
    if sys.argv[1:]==['--make']:make()
    print(json.dumps(check(),indent=2))

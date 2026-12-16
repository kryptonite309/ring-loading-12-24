"""Closed comparisons for equality at C_7. The tested deviation is strict."""
from pathlib import Path
from rankcheck import need,verify
import gzip,hashlib,json,sys
HERE=Path(__file__).resolve().parent
order='0243414'
cases=[(i,s) for i in range(4) for s in (-1,1)]
def check():
    b=gzip.decompress((HERE/'unique.gz').read_bytes())
    it=iter(b)
    rows=[verify(order,it,p=19,q=18,exception=pair) for pair in cases]
    need(next(it,None) is None)
    return dict(order=order,raw_sha256=hashlib.sha256(b).hexdigest(),tests=cases,rows=rows,
                totals={k:sum(t[k] for t in rows) for k in rows[0]})
def source():
    from rankmake import source as base
    code=base()
    def sub(old,new):
        nonlocal code
        need(code.count(old)==1)
        code=code.replace(old,new)
    sub('string schedule;', 'string schedule; int pos=0, dir=1;')
    sub('else if(arg=="--tie")','''else if(arg=="--pos")pos=stoi(argv[++i]);
        else if(arg=="--dir")dir=stoi(argv[++i]);
        else if(arg=="--tie")''')
    sub('test[q].h=-numerator;','test[q].h=-numerator; test[q].a[0]=0;')
    sub('if(!add(child,q))return false;','q.a[0]=0; if(!add(child,q))return false;')
    sub('found=-1;best=det*numerator;', 'found=-1;best=det*numerator-1;')
    sub('for(int i=0;i<M;i++){\n            Raw r(denominator);', '''raw[2].a[0]=0;
        f.y[2].a[W]=denominator;
        f.y[2].a[0]=1;
        for(int i=0;i<M;i++){
            Raw r(denominator);''')
    sub('for(const auto& w:words)if(w.size==1){','''{
            Raw r((8+2*pos)*dir);
            r.demand(int(schedule.find(char('0'+pos))),dir);
            if(!add(f,r))return false;
        }
        for(const auto& w:words)if(w.size==1){''')
    # A weak subsystem can already be inconsistent for every margin.
    # The offending basic slack has a negative constant and no entering
    # column. Read its raw basis identity; the verifier checks the sum.
    sub('if(m<0)fail("no dual pivot");','''if(m<0){
                if(t.a[W]>=0 || f.basic[k]<0)fail("unusable constant");
                int len=1;
                for(int j=0;j<W;j++)len+=t.a[j]!=0;
                putchar_unlocked('L');putchar_unlocked(len);
                emit_num(f.basic[k]);emit_num(integer(f.det));
                for(int j=0;j<W;j++)if(t.a[j]!=0){
                    emit_num(f.nb[j]);emit_num(integer(t.a[j]));
                }
                st.leaves++;return false;
            }''')
    return code
def make():
    import tempfile,subprocess as sp
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        (root/'solver.cpp').write_text(source())
        sp.run(['g++','-std=c++20','-O3','-ffp-contract=off','-DCOUNT=7',
                'solver.cpp','-o','solver'],cwd=d,check=True)
        bundle=bytearray()
        for i,s in cases:
            raw=sp.check_output(['./solver','--order',order,'--num','19','--den','18',
                                 '--pos',str(i),'--dir',str(s)],cwd=d)
            print(i,s,verify(order,iter(raw),end=True,p=19,q=18,exception=(i,s)),
                  file=sys.stderr,flush=True)
            bundle+=raw
        with (HERE/'unique.gz').open('xb') as f:
            f.write(gzip.compress(bytes(bundle),mtime=0))
if __name__=='__main__':
    if sys.argv[1:]==['--make']:make()
    print(json.dumps(check(),indent=2))

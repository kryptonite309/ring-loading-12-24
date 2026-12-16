"""Create a portable compressed preorder proof. Generation uses g++ under Linux.
Verification in smallcheck.py needs only Python 3.10 or newer.
"""
import gzip, tempfile, subprocess as sp, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'stream'))
from emit import instrument
from smallcheck import targets,verify
def make(n,source):
    txt=instrument(source)
    p,q=targets[n]
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        (root/'search.cpp').write_text(txt)
        sp.run(['g++','-std=c++20','-O3','-march=native','-ffp-contract=off',
                '-DCOUNT='+str(n),'search.cpp','-o','probe'],cwd=root,check=True)
        body=sp.check_output(['./probe','--strategy','1','--num',str(p),'--den',str(q)],cwd=root)
    status=verify(n,body)
    with (HERE/f'proof{n}.gz').open('xb') as f:
        f.write(gzip.compress(body,compresslevel=6,mtime=0))
    print(status,flush=True)
if __name__=='__main__':
    for n in targets:make(n,HERE.parents[1]/'continuous'/'search.cpp')

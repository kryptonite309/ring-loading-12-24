"""Fail-closed tests against both independent compiled checkers."""
from pathlib import Path
import json,subprocess as sp,sys,hashlib

def run(root,n):
    flags=['--strategy','1']
    if n==12:flags+=['--num','45','--den','40','--slack','1']
    if n>8:flags+=['--contract']
    depth=3
    seq=sp.check_output(['./producer',*flags,'--split',str(depth),'/dev/null'],cwd=root)
    def trial(blob,depth=depth,positive=False):
        t=sp.run(['./checker','split',str(depth)],input=blob,capture_output=True,cwd=root)
        if positive:
            if t.returncode or not t.stdout.splitlines()[-1].startswith(b'OK root '):raise ValueError(t.stderr)
        elif t.returncode!=1 or not t.stderr.startswith(b'REJECT '):raise ValueError("damage escaped")
        return t.stderr.strip().decode()
    trial(seq,positive=True)
    def integer(pos):
        val=0;offset=0
        while True:
            c=seq[pos];pos+=1
            val|=(c&127)<<offset;offset+=7
            if c<128:return val,pos
    pos=0;leaf=None
    while pos<len(seq):
        tag=seq[pos];pos+=1
        if tag==ord('B'):_,pos=integer(pos)
        elif tag==ord('F'):pass
        elif tag==ord('L'):
            start=pos-1;length=seq[pos];pos+=1
            atoms=[]
            for j in range(length):
                idx,b=integer(pos);w,end=integer(b)
                atoms.append((pos,b,end,idx,w))
                pos=end
            if length>=2:
                leaf=(start,pos,atoms)
                break
        else:raise ValueError('wrong format')
    if leaf is None:raise ValueError('no control leaf')
    start,end,data=leaf
    a,b,c,idx,weight=next(item for item in data if item[3]>0)
    checks={
      'truncated':trial(seq[:-1]),
      'trailing':trial(seq+b'F'),
      'missing_subtree':trial(seq[:start]+seq[end:]),
      'wrong_depth':trial(seq,depth+1),
      'root_delegation':trial(b'F'),
      'branch_out_of_range':trial(b'B\x80\x40'),
      'empty_leaf':trial(b'L\x00'),
      'fake_constant':trial(b'L\x01\x00\x01'),
      'excessive_weight':trial(seq[:b]+b'\xff\xff\xff\xff\xff\x7f'+seq[c:]),
      'unknown_row':trial(seq[:a]+b'\xff\x7f'+seq[b:]),
      'zero_weight':trial(seq[:b]+b'\x00'+seq[c:]),
      'price_imbalance':trial(seq[:b]+bytes([1 if weight!=1 else 2])+seq[c:]),
    }
    return dict(n=n,good_accepted=True,bytes=len(seq),sha256=hashlib.sha256(seq).hexdigest(),rejected=checks)
if __name__=='__main__':
    print(json.dumps([run(Path(p),n) for n,p in enumerate(sys.argv[1:],8)],indent=2))

"""Generate ordinary Lean proof terms from a small real-domain certificate."""
from dataclasses import dataclass
from pathlib import Path
from collections import Counter
from functools import lru_cache
import argparse
import gzip
import hashlib
import math

HERE = Path(__file__).resolve().parent
OUT = HERE / 'C95'
SOURCE = HERE.parent / 'independent' / 'small'
PARAMS = {
    6: (1, 1, '3a6f3edc868b4804d7d20f3840ed9adefa43afbcaf78c277ef83d0cb4caec9dd'),
    7: (19, 18, '37e85d711b6a58d630116b6e9976d8b21588f0f498d4ad43ca9e48db7e040758'),
}
RADIX = 16777216


@dataclass(frozen=True)
class Form:
    p: int
    n: int
    c: int

    def __neg__(self):
        return Form(self.n, self.p, self.c)

    def __add__(self, other):
        return Form(self.p + other.p, self.n + other.n, self.c + other.c)

    def __sub__(self, other):
        return self + (-other)

    def __rmul__(self, k):
        assert k >= 0
        return Form(k*self.p, k*self.n, k*self.c)

    def lean(self):
        return f'⟨{self.p},{self.n},{self.c}⟩'


@dataclass(frozen=True)
class Row:
    f: Form
    strict: bool
    factor: int = 2

    def lean(self):
        return '⟨' + self.f.lean() + ',' + str(self.strict).lower() + '⟩'


def atom(i):
    return Form(RADIX**i, 0, 1)


def direction(w, j):
    return 1 if (w >> j) & 1 else -1


def turns(n, w):
    bit = [direction(w, j) for j in range(n)]
    return [i for i, v in enumerate(bit) if v != (bit[i+1] if i+1<n else -bit[0])]


def coeffs(n, w, i):
    for j in range(n):
        r = direction(w, j)
        yield 2*j+(r == 1), (1 if i < j else -1)*direction(w, i)*r


def priority(n, w, i):
    return sum(sign * (1 << (2*n-k if k > 0 else 0)) for k, sign in coeffs(n, w, i))


def threshold(n, w, i):
    p, q, _ = PARAMS[n]
    f = p*atom(0)
    for k, sign in coeffs(n, w, i):
        f = f + q*(atom(k+1) if sign > 0 else -atom(k+1))
    return f


@lru_cache(None)
def branches(n, w):
    ts = turns(n, w)
    order = sorted(ts, key=lambda i: priority(n, w, i))
    fs = [threshold(n, w, i) for i in order]
    out = []
    for i, a in enumerate(fs):
        earlier = list(range(i))[::-1]
        after = list(range(i+1, len(fs)))
        rows = [Row(a, True)] + [Row(a-fs[j], j<i, 1) for j in earlier+after]
        # Translate a child in the compressed stream to its order in the proof.
        old = [order[i]] + [k for k in ts if k != order[i]]
        new = [order[i]] + [order[j] for j in earlier+after]
        perm = [new.index(k) for k in old]
        out.append((ts.index(order[i]), rows, perm))
    return out


def roots(n):
    p, q, _ = PARAMS[n]
    a = [q * atom(j+1) for j in range(2*n)]
    d = [a[2*j] + a[2*j+1] for j in range(n)]
    base = [-(q*atom(0)), -a[0]]
    base += [a[0]-v for v in a[1:]]
    base += [v - q*atom(0) for v in d]
    base.append(d[-1]-d[1])
    rows = [Row(v,False) for v in base]
    for w in range(1<<n):
        ts = turns(n,w)
        if len(ts) == 1:
            rows.append(Row(threshold(n,w,ts[0]),True))
    return rows


@dataclass
class Tree:
    word: int
    body: list
    leaves: int
    uid: int


def parse(n):
    raw = gzip.decompress((SOURCE / f'proof{n}.gz').read_bytes())
    if hashlib.sha256(raw).hexdigest() != PARAMS[n][2]:
        raise ValueError('unexpected input hash')
    it = iter(raw)
    counter = Counter()
    def var():
        x = 0
        for j in range(0,42,7):
            b = next(it)
            x |= (b & 127) << j
            if b < 128:
                return x
        raise ValueError('bad integer')
    def read():
        op = next(it)
        if op == 76:
            count = next(it)
            counter['leaves'] += 1
            counter['terms'] += count
            return Tree(-1,[(var(),var()) for _ in range(count)],1,0)
        if op != 66:
            raise ValueError('unexpected opcode')
        w = var()
        if not 0 <= w < 1<<n:
            raise ValueError('unknown sign word')
        counter['nodes'] += 1
        uid = counter['nodes']
        ts = turns(n,w)
        assert len(ts) > 1
        kids = [read() for _ in ts]
        return Tree(w,kids,sum(child.leaves for child in kids),uid)
    t = read()
    assert next(it,None) is None
    print('parsed', n, dict(counter))
    return t


def group_literal(rows):
    return '[' + ','.join(r.lean() for r in rows) + ']'


def word_literal(n,w):
    return '[' + ',\n      '.join(group_literal(rows) for _,rows,_ in branches(n,w)) + ']'


def split_rule(k):
    rows = [[f'a{i}_{j}' for j in range(k)] for i in range(k)]
    lines = [f'theorem split{k} {{d : ℕ}} {{x : Fin d → ℝ}}']
    for row in rows:
        lines.append('    {' + ' '.join(row) + ' : Row}')
    lines.append('    (alts : Alternatives x [' + ', '.join('[' + ','.join(row) + ']' for row in rows) + '])')
    for i,row in enumerate(rows):
        lines.append('    (c' + str(i) + ' : ' + ' → '.join('Holds x '+r for r in row) + ' → False)')
    lines[-1] += ' : False := by'
    for i,row in enumerate(rows):
        lines += ['  rcases alts with rows | alts',
                  '  · rcases rows with ⟨' + ', '.join(f'h{j}' for j in range(k)) + ', _⟩',
                  f'    exact c{i} ' + ' '.join(f'h{j}' for j in range(k))]
    lines += ['  exact alts','']
    return '\n'.join(lines)


def prelude(n, imports):
    return 'module\n\n'+'\n'.join('public import C95.'+f for f in imports)+f'''

@[expose] public section
noncomputable section
namespace C95.Cert.Size{n}

'''


def save(n, stem, text):
    file = OUT / (stem + '.lean')
    text += f'\nend C95.Cert.Size{n}\n'
    if not file.exists() or file.read_text() != text:
        file.write_text(text,encoding='utf-8')
    print(file.name, len(text))


def assumptions(n):
    text = prelude(n,['FiniteCore'])
    text += 'set_option maxRecDepth 8192\nset_option maxHeartbeats 1000000\n\n'
    for k in range(3,n+1,2):
        text += split_rule(k)+'\n'
    text += f'structure Cases (x : Fin {2*n+1} → ℝ) : Prop where\n'
    text += '  one : x 0 = 1\n'
    for i,r in enumerate(roots(n)):
        text += f'  h{i} : Holds x {r.lean()}\n'
    for w in range(1<<n):
        if len(turns(n,w)) > 1:
            text += f'  w{w} : Alternatives x {word_literal(n,w)}\n'
    save(n,f'Cases{n}',text)


def bridge(n):
    p,q,_=PARAMS[n]
    rows=['coords_one u v','h.root0','h.root1']
    rows += [f'h.root{"V" if j%2 else "U"} {j//2}' for j in range(1,2*n)]
    rows += [f'h.rootCap {i}' for i in range(n)]
    rows.append('h.rootEnds')
    multi=[]
    for w in range(1<<n):
        order=sorted(turns(n,w),key=lambda i: priority(n,w,i))
        prefix=f'(show ∀ j : Fin {n}, turn (by decide) (word {n} {w}) j = true → '
        if len(order)==1:
            i=order[0]
            rows.append(f'h.single (word {n} {w}) {i}\n      '+prefix+f'j = {i} from by decide)')
        else:
            idx='['+','.join(map(str,order))+']'
            multi.append(f'h.several (word {n} {w}) {idx}\n      '+prefix+f'j ∈ {idx} from by decide)')
    text=prelude(n,['FiniteBridge',f'Cases{n}'])
    text+='set_option maxRecDepth 8192\nset_option maxHeartbeats 12000000\n\n'
    text+='private theorem recode {d : ℕ} {x : Fin d → ℝ} {a b : Row} (h : Holds x a) (eq : a = b) : Holds x b := eq ▸ h\n\n'
    def u(i):
        return f'(uf {q} ({i} : Fin {n}))'
    def v(i):
        return f'(vf {q} ({i} : Fin {n}))'
    def width(i):
        return f'({u(i)}.plus {v(i)})'
    forms=[None,u(0)+'.flip']
    forms += [u(0)+'.minus '+(v(j//2) if j%2 else u(j//2)) for j in range(1,2*n)]
    forms += [None]*n+[width(n-1)+'.minus '+width(1)]
    for i,f in enumerate(forms):
        if f is not None:
            rows[i+1]=f'by\n    have tmp : Holds (coords u v) ⟨{f}, false⟩ := '+rows[i+1]+'\n    exact recode tmp (by decide +kernel)'
    def individual(tag, prop, term):
        return f'private theorem {tag} {{u v : Fin {n} → ℝ}} (h : Test {p} {q} u v) :\n    {prop} :=\n  {term}\n\n'
    parts=['coords_one u v']
    for i,row in enumerate(roots(n)):
        name=f'fromBase{i}'
        text+=individual(name,'Holds (coords u v) '+row.lean(),rows[i+1])
        parts.append(name+' h')
    words=[w for w in range(1<<n) if len(turns(n,w))>1]
    for w,term in zip(words,multi,strict=True):
        name=f'fromWord{w}'
        text+=individual(name,'Alternatives (coords u v) '+word_literal(n,w),term)
        parts.append(name+' h')
    text+=f'theorem instantiate {{u v : Fin {n} → ℝ}} (h : Test {p} {q} u v) : Cases (coords u v) :=\n'
    text+='  ⟨'+',\n    '.join(parts)+'⟩\n'
    save(n,f'Instantiate{n}',text)


class Emitter:
    def __init__(self,n,cap):
        self.n,self.cap=n,cap
        self.blocks=[]
        self.strict=Counter()

    def leaf(self,terms,ctx):
        expr='(Holds.zero x)'
        count=0
        total=Form(0,0,0)
        for i,v in reversed(terms):
            name,row=ctx[i]
            count+=row.strict
            k=v*row.factor
            total=total+k*row.f
            expr=f'(Holds.combine {name} {k-1} {expr})'
        assert count>0 and total.p>=total.n and total.c+total.p-total.n<RADIX
        self.strict[count]+=1
        return f'Holds.contradiction {expr} h.one rfl'

    def subtree(self,t,ctx,anc,depth,top=False):
        if t.word<0:
            return self.leaf(t.body,ctx)
        w=t.word
        kids=branches(self.n,w)
        split=not top and t.leaves>self.cap
        pad='  '*(depth+1)
        lines=[f'split{len(kids)} h.w{w}']
        for k,(j,rows,perm) in enumerate(kids):
            names=[f'r{t.uid}_{k}_{i}' for i in range(len(rows))]
            group=list(zip(names,rows))
            nxt=ctx+[group[i] for i in perm]
            val=self.subtree(t.body[j],nxt,anc+group,0 if split else depth+1)
            lines.append(pad+'(fun '+' '.join(names)+' =>\n'+pad+'  '+val+')')
        expr='\n'.join(lines)
        if split:
            head=f'private theorem node{t.uid} {{x : Fin {2*self.n+1} → ℝ}} (h : Cases x)'
            for name,r in anc:
                head+=f'\n    ({name} : Holds x {r.lean()})'
            self.blocks.append(head+' : False :=\n  '+expr+'\n')
            return f'node{t.uid} h '+' '.join(a for a,_ in anc)
        return expr

    def write(self,t):
        n=self.n
        ctx=[(f'h.h{i}',row) for i,row in enumerate(roots(n))]
        expr=self.subtree(t,ctx,[],0,True)
        options='set_option maxRecDepth 8192\nset_option maxHeartbeats 3000000\n'
        options+='set_option linter.unusedVariables false\n\n'
        last=f'Cases{n}'
        carry=[]
        ordinal=0
        size=0
        for piece in self.blocks:
            if n==7 and size+len(piece)>2100000:
                stem=f'Replay{n}Part{ordinal:02d}'
                save(n,stem,prelude(n,[last])+options+'\n'.join(carry))
                ordinal+=1
                last=stem
                carry=[]
                size=0
            carry.append(piece.replace('private theorem','theorem') if n==7 else piece)
            size+=len(piece)
        text=prelude(n,[last])+options+'\n'.join(carry)
        text+=f'\ntheorem impossible {{x : Fin {2*n+1} → ℝ}} (h : Cases x) : False :=\n  '+expr+'\n'
        print('leaf strict terms',dict(self.strict),'blocks',len(self.blocks))
        save(n,f'Replay{n}',text)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,choices=(6,7))
    p.add_argument('--chunk',type=int,default=32)
    args=p.parse_args()
    tree=parse(args.n)
    assumptions(args.n)
    bridge(args.n)
    Emitter(args.n,args.chunk).write(tree)


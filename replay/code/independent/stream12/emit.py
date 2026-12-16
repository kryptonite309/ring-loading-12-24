"""Add an untrusted byte emitter to the prover. No changes to decisions."""
from pathlib import Path
from hashlib import sha256

EXPECTED="ce06be600bfc92145dc1dd4ee9fca78c2b97c4694908aedbddd61cc92e08ab3f"
def instrument(source):
    orig=source.read_bytes()
    if sha256(orig).hexdigest()!=EXPECTED:raise ValueError("compact.cpp changed")
    src=orig.decode()
    def sub(old,new):
        nonlocal src
        if src.count(old)!=1:raise ValueError("instrumentation mismatch")
        src=src.replace(old,new)
    sub('struct Solver {', '''inline void emit_num(unsigned long long v){
        while(v>=128){putchar_unlocked(128|(v&127));v>>=7;}
        putchar_unlocked(int(v));
    }
    struct Solver {''')
    sub('st.leaves++;','''int len=0;
        for(int j=0;j<W;j++)len+=f.y[0].a[j]!=0;
        putchar_unlocked('L');putchar_unlocked(len);
        for(int j=0;j<W;j++)if(f.y[0].a[j]!=0){
            emit_num(f.nb[j]);emit_num(integer(f.y[0].a[j]));
        }
        st.leaves++;''')
    sub('if(depth==split_depth){', '''if(depth==split_depth){
            putchar_unlocked('F');''')
    sub('decision[depth]=c;', '''decision[depth]=c;
        putchar_unlocked('B');emit_num(c);''')
    sub('printf("part=%s ",id.c_str());','')
    sub('printf("m=%d target=', 'if(false)printf("m=%d target=')
    sub('fflush(stdout);','if(ferror(stdout))exit(6);')
    return src

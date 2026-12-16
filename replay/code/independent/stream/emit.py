"""Add an untrusted byte emitter to the prover. No changes to decisions."""
from pathlib import Path
from hashlib import sha256

EXPECTED="23b18ddbe4042282699957c522d536d2f9d1e1e938103f636c48577f81c67203"
def instrument(source):
    orig=source.read_bytes()
    if sha256(orig).hexdigest() not in (EXPECTED,"bea7c379d952dd57340690680656f7a7cf68f3a05190bbb77185615ac9f61161"):raise ValueError("search.cpp changed")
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

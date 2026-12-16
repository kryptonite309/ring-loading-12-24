// Check a preorder proof of C_12 <= 9/8 conditional on C_11 <= 11/10, independently of the search code.
// The only input from the optimizer is an untrusted byte stream on stdin.
// No LP, floating point, raw solver rows, or computed path values are used.
// Input order is fixed. A branch gives a word, never its number of children.
// The checker constructs and visits ALL peak positions in that word.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
#ifndef COUNT
#error Specify COUNT
#endif
constexpr int n=COUNT;
static_assert(n==12);
using i64=int64_t;
constexpr int N=(1<<n), W=2*n;
struct Form {
    // Coordinates: all down magnitudes, all up magnitudes, then constant.
    // Row r means r dot (u,v,1) < 0, in units of 1/40.
    array<int,W+1> z{};
};
struct Atom {int cut; Form x;};
using Path=vector<Atom>;
static array<Path,N> paths;
constexpr int maxrows=1200;
static array<Form,maxrows> rows;
static int nr;
static i64 branches,leaves,parts,terms,highest;
static int fork_at=-1;
static string ids;
static vector<int> chosen;
static void check(bool p,const char *msg){
    if(!p)throw runtime_error(msg);
}
static void push(const Form& v){
    check(nr<maxrows,"formula list too long");
    rows[nr++]=v;
}
static int sign_at(int word,int i){
    if(i==n)return -sign_at(word,0);
    return (word>>i)&1 ? 1 : -1;
}
static void make_words(){
    for(int w=0;w<N;w++){
        // Twice the prefix minus the full sum, initially minus the full sum.
        Form height{};
        for(int i=0;i<n;i++)height.z[(sign_at(w,i)>0?n:0)+i]=-sign_at(w,i);
        for(int i=0;i<n;i++){
            int s=sign_at(w,i);
            height.z[(s>0?n:0)+i]+=2*s;
            if(s==sign_at(w,i+1))continue;
            Form r{};
            for(int j=0;j<W;j++)r.z[j]=-s*height.z[j];
            r.z[W]=45;
            paths[w].push_back({i,r});
        }
        check(paths[w].size()%2==1,"peak parity");
    }
}
static void start(){
    nr=0;
    Form r{};r.z[W]=-40;push(r);  // tautology
    r={};r.z[0]=-1;r.z[W]=1;push(r); // u_0>1/40 in original units
    for(int i=1;i<W;i++){
        r={};r.z[0]=1;
        r.z[(i%2)*n+i/2]=-1;push(r); // u_0 is the least magnitude
    }
    for(int i=0;i<n;i++){
        r={};r.z[i]=r.z[n+i]=1;r.z[W]=-40;push(r);
    }
    r={};r.z[n-1]=r.z[2*n-1]=1;r.z[1]=r.z[n+1]=-1;push(r);
    if constexpr(n>8){ // requires the previous length's bound
        for(int i=0;i<n;i++){
            r={};int j=(i+1)%n;
            r.z[i]=r.z[n+i]=r.z[j]=r.z[n+j]=-1;r.z[W]=42;push(r);
        }
    }
    for(const auto &p:paths)if(p.size()==1)push(p.front().x);
}
static void action(int word,int pick){
    check(word>=0 && word<N,"bad branch word");
    const Path& p=paths[word];
    check(pick>=0 && pick<int(p.size()),"bad peak index");
    const Form& f=p[pick].x;push(f);
    for(int j=0;j<int(p.size());j++)if(j!=pick){
        Form z{};
        for(int k=0;k<W;k++){
            int a=f.z[k]-p[j].x.z[k];
            check(a%2==0,"peak comparison");
            z.z[k]=a/2;
        }
        push(z);
    }
}
static inline int next_byte(){
    int c=getchar_unlocked();
    check(c!=EOF,"unexpected end of proof");
    return c;
}
static inline i64 var(){
    i64 a=0;
    for(int i=0;i<42;i+=7){
        int c=next_byte();a|=i64(c&127)<<i;
        if(c<128)return a;
    }
    throw runtime_error("long integer");
}
static inline void reject(){
    int cnt=next_byte();
    check(cnt>0 && cnt<=W+1,"empty or oversize certificate");
    // (W+1) * 2^39 * 45 < 2^50. Every partial sum fits in int64_t.
    array<i64,W+1> acc{};
    for(int j=0;j<cnt;j++){
        i64 idx=var(),z=var();
        check(idx<nr && z>=1 && z<=(1LL<<39),"weight or row outside range");
        const auto &r=rows[idx].z;
        for(int k=0;k<=W;k++)acc[k]+=r[k]*z;
    }
    for(int k=0;k<W;k++)check(acc[k]==0,"uncancelled magnitude");
    check(acc[W]>=0,"wrong constant");
    terms+=cnt;leaves++;
}
static void verify(int depth){
    check(depth<=80,"depth limit");
    highest=max(highest,i64(depth));
    int tag=next_byte();
    if(tag=='L'){reject();return;}
    if(tag=='F'){
        check(fork_at==depth && depth>=1,"unauthorized delegation");
        cout<<"F "<<ids;
        for(int w:chosen)cout<<' '<<w;
        cout<<'\n';
        parts++;
        return;
    }
    check(tag=='B',"expected L, F or B");
    i64 w=var();
    check(w<N,"word out of range");
    branches++;
    int base=nr;chosen.push_back(int(w));
    for(int i=0;i<int(paths[w].size());i++){
        action(int(w),i);
        ids.push_back("0123456789ab"[i]);
        verify(depth+1);
        ids.pop_back();
        nr=base;
    }
    chosen.pop_back();
}
static void summary(const string &key){
    cout<<"OK "<<key<<' '<<branches<<' '<<leaves<<' '<<terms<<' '<<highest<<' '<<parts<<'\n';
    branches=leaves=terms=parts=highest=0;
}
int main(int argc,char**argv)try{
    check(argc==3,"usage: check split depth | check batch trusted-prefix-file");
    make_words();
    string mode=argv[1];
    if(mode=="split"){
        fork_at=stoi(argv[2]);check(fork_at>0 && fork_at<80,"split depth");
        start();verify(0);summary("root");
    }else{
        check(mode=="batch","mode");ifstream f(argv[2]);
        check(f.good(),"prefix file");string line;
        int seen=0;
        while(getline(f,line)){
            istringstream in(line);string key;
            check(bool(in>>key) && key.size()<80,"empty or long key");
            start();
            for(char c:key){
                int word;
                check(bool(in>>word),"incomplete prefix");
                auto i=string("0123456789ab").find(c);
                check(i!=string::npos,"bad prefix character");
                action(word,int(i));
            }
            string more;check(!(in>>more),"trailing prefix data");
            verify(int(key.size()));summary(key);seen++;
        }
        check(f.eof() && seen>0,"batch read failure");
    }
    check(getchar_unlocked()==EOF && feof(stdin) && !ferror(stdin),"trailing bytes or read error");
    cout.flush();check(cout.good(),"report write failure");
    return 0;
}catch(const exception& e){
    cerr<<"REJECT "<<e.what()<<'\n';return 1;
}

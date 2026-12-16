/* Internal research, 2026-12-15. Independent implementation.
   See METHODS.md for the Shoal #12 proof and the original sources of the reductions.
   Compile with g++ -std=c++20 -O3 -march=native -ffp-contract=off -DCOUNT=8.
   Candidate arithmetic is advisory. An exact identity is mandatory at every prune. */
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <sstream>
#include <string>
#include <vector>
#ifdef __AVX512VNNI__
#include <immintrin.h>
#endif
using namespace std;
#ifndef COUNT
#define COUNT 8
#endif
#ifdef NDEBUG
#error Assertions are required
#endif
namespace {
constexpr int M=COUNT, W=2*M+1, C=((W+1+7)/8)*8, N=1<<M;
constexpr int MAXDEPTH=80, CAP=1152;
static_assert(M>=3 && M<=12);
int numerator=11, denominator=10;
bool contract=false, damage=false;
int slack=0, fixed_widths=0, anchored=0, tie_rule=0, strategy=0;
int split_depth=-1;
string batchfile, prefix, manifest;
ofstream frontier;
long long limit=-1;
using Clock=chrono::steady_clock;
Clock::time_point start;
double seconds(){return chrono::duration<double>(Clock::now()-start).count();}
using I=long long;
struct Raw {
    int a[C]={};
    int h=0;
    Raw(int bound=0):h(bound){a[0]=1;}
    void demand(int i,int sign){a[2*i+1]=a[2*i+2]=sign;}
};
struct Word {
    int size=0;
    int sign[M],entry[M],peak[M];
    Raw test[M];
    void init(int code){
        for(int i=0;i<M;i++){
            sign[i]=(code>>i&1)?1:-1;
            entry[i]=2*i+1+(code>>i&1);
        }
        for(int i=0;i<M;i++)if(sign[i]!=(i+1<M?sign[i+1]:-sign[0])){
            int q=size++;peak[q]=i;
            test[q].h=-numerator;
            for(int j=0;j<M;j++)test[q].a[entry[j]]=sign[i]*sign[j]*(j<=i?-1:1);
        }
        assert(size>0 && (size&1));
    }
};
Word words[N];
struct alignas(64) Row {
    double a[C];
};
struct State {
    double det;
    int count, nb[W];
    Row y[W];
    void clone(const State& q){
        *this=q;
    }
    void begin(){
        count=W;det=1;
        memset(y,0,W*sizeof(Row));
        for(int i=0;i<W;i++){
            nb[i]=i;
            y[i].a[W]=(i<2?1:2)*denominator;
            y[i].a[0]=i<2?1:2;
            if(i>=1)y[i].a[i]=-1;
            if(i>=2)y[i].a[1]=-1;
        }
    }
};
struct Stats {
    I nodes=0,leaves=0,add=0,pivots=0,calls=0,single=0;
    int depth=0,maxrows=0;
    void report(int done){
        printf("m=%d target=%d/%d contraction=%d slack=%d full=%d anchored=%d tie=%d strategy=%d nodes=%lld leaves=%lld add=%lld pivots=%lld find=%lld depth=%d rows=%d completed=%d seconds=%.3f\n",
               M,numerator,denominator,int(contract),slack,fixed_widths,anchored,tie_rule,strategy,nodes,leaves,add,pivots,calls,depth,maxrows,done,seconds());
        fflush(stdout);
    }
};
struct Solver {
    Stats st;
    unique_ptr<State[]> stack=make_unique<State[]>(MAXDEPTH+2);
    Raw raw[CAP];
    static constexpr int GROUPS=(W+1)/2;
    struct alignas(64) Batch{int16_t pairs[GROUPS][16][2];};
    Batch packed[CAP/16]={};
    void pack(int k){
        const Raw& r=raw[k];
        auto& p=packed[k/16];
        for(int j=0;j<W;j++)p.pairs[j/2][k%16][j%2]=r.a[j];
        p.pairs[W/2][k%16][1]=-r.h;
    }
    int path[MAXDEPTH+2],decision[MAXDEPTH+2],current=0;
    int signs[M],order[M];
    I best=0, left[M],right[M];
    int found=0;
    int no_pos=0,no_neg=0;
    [[noreturn]] void fail(const char* msg){
        fprintf(stderr,"STOP %s path",msg);
        for(int k=0;k<current;k++)fprintf(stderr," %d.%d",decision[k],path[k]);
        fprintf(stderr,"\n");st.report(0);exit(2);
    }
    I integer(double value){
        if(!(value>=-(1LL<<39) && value<=(1LL<<39) && round(value)==value))fail("untrusted integer");
        return I(value);
    }
    __attribute__((noinline)) void verify(const State& f){
        I d=integer(f.det), b=integer(f.y[0].a[W]);
        if(d<=0 || b>0)fail("bad orientation");
        alignas(64) I coeff[C]={};
        I rhs=0;
        for(int j=0;j<W;j++){
            I z=integer(f.y[0].a[j]);
            if(!z)continue;
            int idx=f.nb[j];
            if(z<0 || idx<0 || idx>=f.count)fail("negative dual weight or stale slack");
            const Raw& r=raw[idx];
            rhs+=z*r.h;
            for(int i=0;i<C;i++)coeff[i]+=z*r.a[i];
        }
        if(damage)rhs++;
        if(coeff[0]!=d || rhs!=b)fail("objective or constant");
        for(int i=1;i<W;i++)if(coeff[i]!=0)fail("unbalanced price");
        st.leaves++;
    }
    // Each inequality is evaluated on the current integer-scale candidate.
    // Candidate selection cannot close a branch. Only verify() may do that.
    inline double excess(const State& f,const Raw& r){
        double v=-f.det*r.h;
        for(int i=0;i<W;i++)v+=f.y[i].a[W]*r.a[i];
        return v;
    }
    int next(const State& f,bool bland){
#ifdef __AVX512VNNI__
        alignas(64) int16_t v[W+1];
        bool small=(f.det<=32767 && f.det>0);
        if(small)v[W]=int16_t(f.det);
        for(int i=0;i<W && small;i++){
            double d=f.y[i].a[W];
            if(!(d>=-32767 && d<=32767))small=false;
            else v[i]=int16_t(d);
        }
        alignas(64) int16_t hi[W+1];
        bool wide=!small;
        if(wide){
            const int cap=(1<<30)/(W+numerator+denominator+2*slack);
            for(int i=0;i<=W;i++){
                double candidate=(i==W?f.det:f.y[i].a[W]);
                if(!(candidate>=-cap && candidate<=cap)){
                    wide=false;break;
                }
                int z=int(candidate);
                v[i]=int16_t(z);
                hi[i]=int16_t((z-int(v[i]))/65536);
            }
        }
        if(small || wide){
            __m512i row[GROUPS],higher[GROUPS];
            for(int j=0;j<GROUPS;j++){
                int pair;
                memcpy(&pair,v+2*j,4);
                row[j]=_mm512_set1_epi32(pair);
                if(wide){
                    memcpy(&pair,hi+2*j,4);
                    higher[j]=_mm512_set1_epi32(pair);
                }
            }
            __m512i high=_mm512_setzero_si512(),pick=_mm512_setzero_si512();
            for(int off=0;off<f.count;off+=16){
                const auto& b=packed[off/16];
                __m512i x=_mm512_setzero_si512(),y=x;
                if(wide){
                    for(int j=0;j<GROUPS;j++){
                        __m512i lane=_mm512_load_si512(b.pairs[j]);
                        x=_mm512_dpwssd_epi32(x,row[j],lane);
                        y=_mm512_dpwssd_epi32(y,higher[j],lane);
                    }
                    y=_mm512_maskz_slli_epi32(0xffff,y,16);
                }else{
                    for(int j=0;j<GROUPS;j++){
                        auto& a=(j&1)?x:y;
                        a=_mm512_dpwssd_epi32(a,row[j],_mm512_load_si512(b.pairs[j]));
                    }
                }
                __m512i value=_mm512_add_epi32(x,y);
                unsigned mask=_mm512_cmpgt_epi32_mask(value,high);
                if(off+16>f.count)mask&=(1u<<(f.count-off))-1u;
                if(bland && mask)return off+__builtin_ctz(mask);
                high=_mm512_mask_mov_epi32(high,mask,value);
                pick=_mm512_mask_mov_epi32(pick,mask,_mm512_set1_epi32(off));
            }
            alignas(64) int idx[16],scores[16];
            _mm512_store_si512(idx,pick);_mm512_store_si512(scores,high);
            int leader=-1,most=0;
            for(int j=0;j<16;j++){
                if(scores[j]>most || (scores[j]==most && idx[j]+j<leader)){
                    most=scores[j];leader=idx[j]+j;
                }
            }
            return leader;
        }
#endif
        int leader=-1;double most=0;
        for(int i=0;i<f.count;i++){
            double value=excess(f,raw[i]);
            if(value>most){most=value;leader=i;if(bland)break;}
        }
        return leader;
    }
    // Fraction-free dual pivots propose nonnegative multipliers.
    // All stopping decisions on pruned subtrees pass through verify().
    inline bool optimize(State& f,int k){
        int iterations=0;
        st.maxrows=max(st.maxrows,f.count);
        while(true){
            if(++iterations>5000)fail("pivot limit");
            Row p;
            const Raw& r=raw[k];
            for(int j=0;j<C;j++)p.a[j]=-r.a[0]*f.y[0].a[j];
            p.a[W]+=f.det*r.h;
            for(int i=1;i<W;i++)if(r.a[i]){
                double factor=-r.a[i];
                for(int j=0;j<C;j++)p.a[j]+=factor*f.y[i].a[j];
            }
            const Row& t=p;
            const Row& goal=f.y[0];
            int m=-1;
            double most=0,pen=0;
            for(int j=0;j<W;j++)if(t.a[j]<0){
                double a=-t.a[j],b=goal.a[j];
                if(m<0 || b*most<a*pen ||
                   (b*most==a*pen && (iterations<40?a>most:f.nb[j]<f.nb[m]))){
                    m=j;most=a;pen=b;
                }
            }
            if(m<0)fail("no dual pivot");
            ++st.pivots;
            double old=f.det;
            double id=1.0/old;
            f.det=most;
            f.nb[m]=k;
            p.a[m]+=old;
            double value=most*goal.a[W]+pen*p.a[W];
            if(value<=0){
                for(int j=0;j<C;j++)
                    f.y[0].a[j]=nearbyint((most*f.y[0].a[j]+pen*p.a[j])*id);
                verify(f);return false;
            }
            for(int i=0;i<W;i++){
                Row& q=f.y[i];
                const double z=q.a[m];
                for(int j=0;j<C;j++)q.a[j]=nearbyint((most*q.a[j]+z*p.a[j])*id);
            }
            int at=next(f,iterations>=40);
            if(at<0)return true;
            k=at;
        }
    }
    inline bool add(State& f,const Raw& r){
        int k=f.count;
        if(k>=CAP)fail("row limit");
        ++st.add;raw[k]=r;pack(k);f.count++;
        return excess(f,r)<=0 || optimize(f,k);
    }
    bool root(State& f){
        f.begin();
        raw[0]=Raw(denominator);
        raw[1]=Raw(-slack);raw[1].a[1]=-1;
        f.y[1].a[W]+=slack;
        for(int i=2;i<W;i++){
            if(!anchored || i==2){
                raw[i]=Raw(0);raw[i].a[1]=1;raw[i].a[i]=-1;
                f.y[i].a[W]+=slack;
            }else{
                raw[i]=Raw(-slack);raw[i].a[i]=-1;
                f.y[i].a[0]=1;f.y[i].a[1]=0;f.y[i].a[W]=denominator+slack;
            }
        }
        for(int i=0;i<W;i++)pack(i);
        for(int i=0;i<M;i++){
            Raw r(denominator);r.demand(i,1);
            if((fixed_widths>>i)&1)r.a[0]=0;
            if(!add(f,r))return false;
            if((fixed_widths>>i)&1){
                Raw q(-denominator);q.demand(i,-1);q.a[0]=0;
                if(!add(f,q))return false;
            }
        }
        if(!anchored){
            Raw orientation;orientation.demand(M-1,1);orientation.demand(1,-1);
            if(!add(f,orientation))return false;
        }
        if(contract)for(int i=0;i<M;i++){
            Raw r(-denominator-2*slack);r.demand(i,-1);r.demand((i+1)%M,-1);
            if(!add(f,r))return false;
            if(fixed_widths>>i&1){
                for(int j:{(i+M-1)%M,(i+1)%M}){
                    Raw g(denominator-2*slack);g.demand(j,1);
                    if(!add(f,g))return false;
                }
            }
        }
        for(const auto& w:words)if(w.size==1){
            if(!add(f,w.test[0]))return false;
            st.single++;
        }
        return true;
    }
    template<int D>
    inline void visit(I total,I lo,I hi,int code){
        if constexpr(D==M){
            I score=max(2*hi-total,total-2*lo);
            if(score<best || (score==best && (found<0 || (tie_rule==0 && words[code].size<words[found].size) ||
               (tie_rule==1 && words[code].size>words[found].size)))){
                best=score;found=code;
            }
        }else{
            I down=total-left[D], up=total+right[D];
            if(hi-down<=best && !(no_neg>>D&1))visit<D+1>(down,min(lo,down),hi,code);
            if(up-lo<=best && !(no_pos>>D&1))visit<D+1>(up,lo,max(hi,up),code|(1<<D));
        }
    }
    __attribute__((noinline)) int choose(const State& f){
        I det=integer(f.det);
        for(int i=0;i<M;i++){
            left[i]=integer(f.y[2*i+1].a[W]);
            right[i]=integer(f.y[2*i+2].a[W]);
        }
        found=-1;best=det*numerator;
        ++st.calls;
        no_pos=no_neg=0;
        if(strategy==1){
            visit<1>(-left[0],-left[0],0,0);
            if(found<0)visit<1>(right[0],0,right[0],1);
        }else if(strategy>=2){
            for(int j=0;j<strategy;j++){
                int at=-1;
                for(int i=0;i<M;i++)if(!((no_pos|no_neg)>>i&1)){
                    if(at<0 || min(left[i],right[i])<min(left[at],right[at]))at=i;
                }
                if(at<0)break;
                (left[at]<right[at]?no_pos:no_neg)|=1<<at;
            }
            visit<0>(0,0,0,0);
            if(found<0){no_pos=no_neg=0;visit<0>(0,0,0,0);}
        }else visit<0>(0,0,0,0);
        if(found<0){
            I bound=LLONG_MAX;
            for(int c=0;c<N;c++){
                I tot=0,lo=0,hi=0;
                for(int i=0;i<M;i++){tot+=(c>>i&1)?right[i]:-left[i];lo=min(lo,tot);hi=max(hi,tot);}
                bound=min(bound,max(2*hi-tot,tot-2*lo));
            }
            cerr<<"candidate denominator "<<det*denominator<<" score "<<bound<<"\n";
            for(int i=0;i<M;i++)cerr<<left[i]<<" "<<right[i]<<"\n";
            fail("candidate witness");
        }
        return found;
    }
    inline bool impose(State& child,const Word& w,int a){
        if(!add(child,w.test[a]))return false;
        for(int b=0;b<w.size;b++)if(a!=b){
            Raw q;
            for(int i=0;i<M;i++){
                int h=w.entry[i];q.a[h]=(w.test[a].a[h]-w.test[b].a[h])/2;
            }
            if(!add(child,q))return false;
        }
        return true;
    }
    void dfs(int depth){
        if(depth==split_depth){
            for(int i=0;i<depth;i++)frontier<<"0123456789ab"[path[i]];
            frontier<<"\n";
            if(!frontier)fail("writing frontier");
            return;
        }
        ++st.nodes;st.depth=max(depth,st.depth);
        if(st.nodes==limit)fail("requested pilot stop");
        if(depth>=MAXDEPTH)fail("depth");
        if((st.nodes&1048575)==0 && batchfile.empty())st.report(0);
        State& f=stack[depth];
        current=depth;
        int c=choose(f);
        decision[depth]=c;
        const auto& w=words[c];
        State& child=stack[depth+1];
        for(int a=0;a<w.size;a++){
            current=depth+1;path[depth]=a;
            child.clone(f);
            if(impose(child,w,a))dfs(depth+1);
        }
    }
    void task(const string& id){
        if(id.empty() || id.size()>=MAXDEPTH)fail("prefix size");
        st={};current=0;
        if(!root(stack[0]))fail("empty root");
        for(int d=0;d<int(id.size());d++){
            decision[d]=choose(stack[d]);
            const Word& w=words[decision[d]];
            path[d]=int(string("0123456789ab").find(id[d]));
            if(path[d]<0 || path[d]>=w.size)fail("prefix id");
            current=d+1;
            stack[d+1].clone(stack[d]);
            if(!impose(stack[d+1],w,path[d]))fail("prefix pruned");
        }
        st={};
        dfs(int(id.size()));
        printf("part=%s ",id.c_str());
        st.report(2);
    }
};
}

int main(int argc,char** argv){
    start=Clock::now();
    for(int i=1;i<argc;i++){
        string arg=argv[i];
        if(arg=="--num")numerator=stoi(argv[++i]);
        else if(arg=="--den")denominator=stoi(argv[++i]);
        else if(arg=="--limit")limit=stoll(argv[++i]);
        else if(arg=="--contract")contract=true;
        else if(arg=="--slack")slack=stoi(argv[++i]);
        else if(arg=="--full")fixed_widths=stoi(argv[++i]);
        else if(arg=="--anchored")anchored=1;
        else if(arg=="--tie")tie_rule=stoi(argv[++i]);
        else if(arg=="--strategy")strategy=stoi(argv[++i]);
        else if(arg=="--split"){split_depth=stoi(argv[++i]);manifest=argv[++i];}
        else if(arg=="--batch")batchfile=argv[++i];
        else if(arg=="--prefix")prefix=argv[++i];
        else if(arg=="--damage")damage=true;
        else{cerr<<"unknown option "<<arg<<"\n";return 2;}
    }
    assert(0<denominator && denominator<=10000 && numerator>0 && numerator<=10000);
    assert(slack>=0 && slack<denominator && (!slack || contract));
    assert(fixed_widths>=0 && fixed_widths<N);
    assert((!anchored || fixed_widths) && (!fixed_widths || contract));
    if(split_depth>=0){
        assert(split_depth>0 && split_depth<MAXDEPTH && prefix.empty() && batchfile.empty());
        frontier.open(manifest);if(!frontier)return 2;
    }
    for(int c=0;c<N;c++)words[c].init(c);
    Solver S;
    if(!batchfile.empty()){
        ifstream in(batchfile);if(!in)return 2;
        string id;
        while(in>>id)S.task(id);
        if(!in.eof())return 2;
        return 0;
    }
    if(!prefix.empty()){S.task(prefix);return 0;}
    if(S.root(S.stack[0]))S.dfs(0);
    if(split_depth>=0){frontier.close();if(!frontier)return 2;}
    S.st.report(split_depth>=0?3:1);
}

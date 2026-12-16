"""Capture and check a seven-leaf exact example from the twelve-pair search.

The default mode uses Python integers and the small JSON alone. It proves
exclusion inside one specified region of the normalized strict search. Other
regions and the reduction from shorter lengths are separate obligations.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

HERE=Path(__file__).resolve().parent
DATA=HERE/"evidence"/"miniature.json"
PREFIX="925106"
M=12
W=2*M+1
if not __debug__:
    raise RuntimeError("Assertions required")


def inequality(rhs):
    # [margin, u_0, v_0, ..., u_11, v_11, right side]
    return [1]+[0]*(W-1)+[rhs]


def peaks(word):
    assert isinstance(word,int) and 0<=word<1<<M
    signs=[1 if word>>i&1 else -1 for i in range(M)]
    signs.append(-signs[0])
    positions=[2*i+(2 if signs[i]>0 else 1) for i in range(M)]
    # Before any step, the signed height is minus the total.
    height=[0]*W
    for i,k in enumerate(positions):
        height[k]=-signs[i]
    rows=[]
    for i,k in enumerate(positions):
        height[k]+=2*signs[i]
        if signs[i]!=signs[i+1]:
            rows.append([1]+[-signs[i]*t for t in height[1:]]+[-45])
    return rows


def root():
    out=[inequality(40),inequality(-1)]
    out[-1][1]=-1
    for j in range(2,W):
        r=inequality(0)
        r[1]=1
        r[j]=-1
        out.append(r)

    def width(r,i,value):
        r[2*i+1]=r[2*i+2]=value
    for i in range(M):
        r=inequality(40)
        width(r,i,1)
        out.append(r)
    r=inequality(0)
    width(r,M-1,1)
    width(r,1,-1)
    out.append(r)
    for i in range(M):
        r=inequality(-42)
        width(r,i,-1)
        width(r,(i+1)%M,-1)
        out.append(r)
    for w in range(1<<M):
        rows=peaks(w)
        if len(rows)==1:
            out.extend(rows)
    assert len(out)==74
    return out


def pick(word,index):
    choices=peaks(word)
    assert isinstance(index,int) and 0<=index<len(choices)
    a=choices[index]
    out=[a]
    for j,b in enumerate(choices):
        if j!=index:
            assert all((x-y)%2==0 for x,y in zip(a,b))
            out.append([1]+[(x-y)//2 for x,y in zip(a[1:],b[1:])])
    return out


def verify(proof):
    domain=root()
    assert proof["prefix"]==PREFIX and len(proof["region"])==len(PREFIX)
    for (word,index),tag in zip(proof["region"],PREFIX):
        assert index==int(tag,12)
        domain.extend(pick(word,index))
    word=proof["word"]
    leaves=proof["children"]
    assert len(leaves)==len(peaks(word))==7
    for index,leaf in enumerate(leaves):
        assert leaf["pick"]==index
        rows=domain+pick(word,index)
        assert len(leaf["terms"])>0
        acc=[0]*(W+1)
        for row,weight in leaf["terms"]:
            assert isinstance(row,int) and 0<=row<len(rows)
            assert isinstance(weight,int) and weight>0
            acc=[a+weight*b for a,b in zip(acc,rows[row])]
        assert acc[0]==leaf["margin"]>0 and acc[-1]==leaf["rhs"]<=0
        assert all(c==0 for c in acc[1:W])
    return len(domain)


def capture():
    code=(HERE/"compact.cpp").read_text()
    emit=r"""
        printf("cert");
        for(int i=0;i<current;i++)printf(" %d.%d",decision[i],path[i]);
        printf(" | %lld %lld |",d,b);
        for(int j=0;j<W;j++)if(f.y[0].a[j]!=0)
            printf(" %d.%lld",f.nb[j],integer(f.y[0].a[j]));
        puts("");
        st.leaves++;
    """
    assert code.count("st.leaves++;")==1
    with TemporaryDirectory(dir=HERE/"pilot") as temp:
        work=Path(temp)
        (work/"sample.cpp").write_text(code.replace("st.leaves++;",emit))
        subprocess.run(["g++","-std=c++20","-O3","-ffp-contract=off","-DCOUNT=12",
                        "sample.cpp","-o","capture"],cwd=work,check=True)
        data=subprocess.check_output(["./capture","--num","45","--den","40","--slack","1",
                                      "--contract","--strategy","1","--prefix",PREFIX],
                                     cwd=work,text=True)
    proof=dict(prefix=PREFIX,children=[])
    def pairs(field):
        return [list(map(int,item.split("."))) for item in field.split()]
    for line in data.splitlines():
        if line.startswith("cert "):
            path,identity,terms=line[5:].split("|")
            decisions=pairs(path)
            word,index=decisions[-1]
            assert proof.setdefault("region",decisions[:-1])==decisions[:-1]
            assert proof.setdefault("word",word)==word
            d,b=map(int,identity.split())
            proof["children"].append(dict(pick=index,margin=d,rhs=b,terms=pairs(terms)))
    verify(proof)
    return proof


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--capture",action="store_true",help="recreate and print the example")
    args=p.parse_args()
    if args.capture:
        print(json.dumps(capture(),sort_keys=True,separators=(",",":")))
    else:
        tree=json.loads(DATA.read_bytes())
        n=verify(tree)
        print(f"Verified seven children of word {tree['word']} under {n} region inequalities.")
        print("This example checks a single branch only.")

"""Cross-check numeric rows and demand lists in the editable manuscript."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

D = Path(__file__).resolve().parent
P = D/"palettes"
G = D/"graphs"


def need(ok, *details):
    if not ok:
        raise ValueError(details)


def read(p):
    return json.loads(p.read_bytes())


def csv(items):
    return ",".join(map(str,items))


def clean(s):
    return re.sub(r"\\texttt\{([^}]+)\}", r"\1", s.replace("$","").replace(r"\,","").strip())


def rows(doc):
    return [clean(line.strip()[:-2]) for line in doc.splitlines()
            if "&" in line and line.strip().endswith(r"\\")]


def audit(text,last):
    cert,orders,graphs = (rows(text[k]) for k in ("certification","orders","realizations"))
    checks = Counter()

    def require_row(section, table, *values):
        s = "&".join(map(str,values))
        need(table.count(s)==1,section,s)
        checks[section] += 1

    def measures(d):
        return (d["nodes"],d["leaves"],d["terms"])

    small = {row["n"]:row for row in read(D/"small/summary.json")}
    for n in range(6,last+1):
        if n<9:
            p = small[n]
            v = measures(p)
            target = p["upper"]
        else:
            p = read(D/("stream12" if n==12 else "stream")/f"n{n}-comparison.json")
            v = p["branches"],p["leaves"],p["terms"]
            target = "45/40" if n==12 else "11/10"
        require_row("continuous",cert,n,target,"---" if n<=8 else "11/10",*v)
    need(len([x for x in cert if x.split("&")[0].isdigit()])==last-5,"continuous rows")

    ranks = read(P/"ranks.json")
    second = read(P/"second.json")
    unique = read(P/"unique.json")
    locus = read(P/"locus.json")
    cases = [("Other orders","1/1",ranks["tested"],ranks),
             ("Second order","21/20",1,second["proof"]),
             ("First-order equality","19/18",len(unique["tests"]),unique["totals"]),
             ("Second-order equality","21/20",len(locus["tests"]),locus["totals"])]
    for name,bound,k,proof in cases:
        require_row("orders",orders,name,bound,k,*measures(proof))
    for order in ("0243414","0424134"):
        alt = [ranks["ties"][order+"-"+str(i)] for i in range(4)]
        need(all(u and all(label in ranks["cases"] for label in u) for u in alt),"ties")
        require_row("ties",orders,order,*(a[0] for a in alt))
        d = second["witnesses"][order]
        require_row("witnesses",orders,order,max(d["widths"]),"u",csv(d["down"]),d["optima"])
        require_row("witnesses",orders,"","","v",csv(d["up"]),"")
    groups = read(P/"allboxes.json")
    need(groups[0]["boxes"]==read(P/"boxes.json")["boxes"],"coordinates")
    for j,d in enumerate(groups):
        flat = sorted(map(int,d["optimal_counts"]))
        for a,b in d["boxes"]:
            tup = [str(x) if x==y else f"[{x},{y}]" for x,y in zip(a,b,strict=True)]
            if j==0:
                require_row("cells",orders,*tup)
            else:
                sizes = sorted(set(d["widths"]))[:-1]
                count = str(flat[0]) if len(flat)==1 else (
                    " or ".join(map(str,flat)) if len(flat)==2 else f"{flat[0]} to {flat[-1]}")
                require_row("cells",orders,"("+csv(sizes)+")","("+csv(tup)+")",count)

    base,alt = read(G/"rings.json"),read(P/"rings.json")
    g = read(G/"summary.json")
    keys = ("daubel7","skutella8","daubel12")
    for name in keys:
        r = g[name]
        require_row("networks",graphs,r["n"],r["demands"],r["D"],r["minimum_length_sum"],
                    r["Lstar"],r["L"],r["gap"],r["cw_zero_mask"])
        require_row("counts",graphs,r["n"],r["L"],r["base_masks"],r["possible_subsets"],
                    r["subset_tests_below_cap"],0,r["optimal_routings"])
    results = read(P/"exact.json")["results"]
    for name in ("sevenB","skutella8","daubel12"):
        y = results[name]
        require_row("variants",graphs,y["n"],csv(y["sizes"]),y["demands"],y["shortest"],
                    y["fractional"],y["integral"],y["gap"],y["below"]["patterns"],y["equal"]["accepted"])

    raw = text["realizations"]
    groups = re.findall(r"\\mathcal ([CA])=\{\}&(.*?)(?=\\mathcal [CA]=\{\}&|\\end\{aligned\})",raw,re.S)
    need("".join(k for k,_ in groups)=="CACACAAA","demand list order")
    actual = [[list(map(int,r.split(","))) for r in re.findall(r"\(([\d,]+)\)",s)] for _,s in groups]
    desired = [base[k][kind] for k in keys for kind in ("cross","links")]
    desired += [alt["sevenB"]["links"],alt["skutella8"]["links"]]
    need(actual==desired,"main or alternate demands")
    checks["lists"] = len(desired)
    w = second["witnesses"]["0424134"]
    need(alt["sevenB"]["cross"]==[list(t) for t in zip(w["down"],w["up"],strict=True)],"cross")
    for key in ("skutella8","daubel12"):
        need(alt[key]["cross"]==base[key]["cross"],"diameter reuse")
    local = {(i,j):d for i,j,d in alt["daubel12"]["links"]}
    need(len(local)==len(alt["daubel12"]["links"]) and
         all(0<=i<24 and 1<=j<=3 for i,j in local),"link range")
    def side(i):
        return [i]+[local.get((i,j),"--") for j in (1,2,3)]
    for i in range(12):
        require_row("links",graphs,*side(i),*side(i+12))
    checks["demand_pairs"] = sum(len(q[k]["cross"])+len(q[k]["links"])
       for q,ks in ((base,keys),(alt,("sevenB","skutella8","daubel12"))) for k in ks)
    return dict(checks)


def main(paper,last):
    src = {n:(paper/(n+".tex")).read_text(encoding="utf-8")
           for n in ("certification","orders","realizations")}
    summary = audit(src,last)
    controls = [
        ("certification",r"14\,004\,546\,293",r"14\,004\,546\,294"),
        ("orders",r"1\,109\,381",r"1\,109\,380"),
        ("orders",r"[-12,-10]",r"[-11,-10]"),
        ("realizations",r"(13,5),\,(2,12)",r"(13,5),\,(2,13)"),
        ("realizations",r"0101000}",r"1101000}"),
        ("realizations",r"10&8&--&4&22",r"10&8&--&5&22")]
    for key,a,b in controls:
        need(a in src[key],key,a)
        try:
            audit({**src,key:src[key].replace(a,b)},last)
        except ValueError:
            continue
        raise ValueError(("undetected mutation",key,a))
    print(json.dumps(dict(checked=summary,corruptions_rejected=len(controls)),indent=2))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--paper",type=Path,default=D.parents[1]/"paper")
    cli.add_argument("--last",type=int,choices=(11,12),default=12)
    a = cli.parse_args()
    main(a.paper,a.last)

"""Negative controls on in-memory copies only. The compressed files are read-only."""
from rank_replay import ROOT,BytesIO,check,decompress,replay,locus_cases,FIRST,SECOND,classify
import json


def rejected(body,args):
    stream=BytesIO(body)
    try:
        replay(stream,*args)
        check(stream.tell()==len(body))
    except ValueError:
        return True
    return False


def main():
    jobs=[("small/proof6.gz",(6,1,1),(7,1,1)),
          ("small/proof7.gz",(7,19,18),(7,18,18)),
          ("palettes/ranks.gz",(7,1,1,classify()[0]),(7,1,1,FIRST)),
          ("palettes/second.gz",(7,21,20,SECOND),(7,20,20,SECOND)),
          ("palettes/unique.gz",(7,19,18,FIRST,(0,-1)),(7,19,18,FIRST,(0,1))),
          ("palettes/locus.gz",locus_cases()[0][1],locus_cases()[1][1])]
    result={}
    for name,args,wrong in jobs:
        raw=decompress((ROOT/name).read_bytes())
        src=BytesIO(raw)
        count=replay(src,*args)["bytes"]
        body=raw[:count]
        check(count>3 and body[-1]<128 and body[:1]==b"B")
        # The last byte is the last weight's terminating payload group.
        # Keep it positive, in-range and canonical. No record size changes.
        alt=(body[-1]+1) if body[-1]<127 else 126
        changed=body[:-1]+bytes([alt])
        out={"truncated":rejected(body[:-1],args),"trailing":rejected(body+b"\x00",args),
             "bad_opcode":rejected(b"X"+body[1:],args),
             "overlong":rejected(b"B\x80\x80\x80\x80\x80\x80\x00"+body[2:],args),
             "weight":rejected(changed,args),"wrong_root":rejected(body,wrong)}
        check(all(out.values()),name,out)
        if name=="small/proof6.gz":
            # The same proof still excludes the smaller region A > 2D.
            check(not rejected(body,(6,2,1)))
            out["weaker_theorem_accepted"]=True
        result[name]=out
    return result


if __name__=="__main__":
    print(json.dumps(main(),indent=2))

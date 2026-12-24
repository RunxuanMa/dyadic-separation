"""Small negative tests. No external packages."""
import json
from copy import deepcopy
from check import PATH, verify
import strip

def reject(f):
    try:
        f()
    except ValueError:
        return
    raise RuntimeError("malformed witness accepted")

def test():
    e=json.loads(PATH.read_text())["6"]
    a=deepcopy(e)
    a["cover"].pop()
    reject(lambda:verify(6,a))
    b=deepcopy(e)
    b["dual"][0]=[]
    reject(lambda:verify(6,b))
    c=deepcopy(e)
    c["dual"][-1][0][1]=-1
    reject(lambda:verify(6,c))
    d=deepcopy(e)
    d["cover"]=["!"]*len(e["cover"])
    reject(lambda:verify(6,d))
    s=json.loads(strip.PATH.read_text())
    a=deepcopy(s)
    a["slabs"].pop()
    reject(lambda:strip.verify(a))
    b=deepcopy(s)
    b["slabs"][0][1][0]=[]
    reject(lambda:strip.verify(b))
    print("PASS: six corrupted proofs rejected")

if __name__=="__main__":
    test()

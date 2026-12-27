"""Rigidity under a bond cap. Same integer conventions as angle_budget."""
from math import isqrt
from angle_budget import S, rt, chord, bisect, heron_min
from ring_sectors import check as sector

assert __debug__


def fee(a, b):
    return min(214*(b-S), 8*S+180*(b-S), 310*(rt+1-a))


def verify():
    todo = [((S,S,S), (rt+1,)*3, 0)]
    count = [0]*5
    depth = 0
    while todo:
        lo, hi, d = todo.pop()
        depth = max(depth,d)
        count[0] += 1
        a,b,c = lo
        A,B,C = hi
        if a>B or b>C or a>C:
            count[1] += 1
            continue
        if max(A,B)<=S+S//1000 and (C<=S+S//1000 or c>=rt+1-S//1000):
            count[2] += 1
            continue
        val = 250*(isqrt(3*heron_min(lo,hi))//S-3*S)
        val -= fee(a,A)+fee(b,B)+fee(c,C)
        if val > 0:
            t = ((a+A)//2, (b+B)//2, (c+C)//2)
            rad = A-t[0]+B-t[1]+C-t[2]
            ch = max(chord(*(t[i:]+t[:i])) for i in range(3))
            # 1.02 * angle error with a sharper chord test below 0.62
            if val > 2550*rad+(1041 if ch*100<=62*S else 1286)*ch:
                count[3] += 1
                continue
        count[4] += 1
        for p,q in bisect(lo,hi):
            todo.append((p,q,d+1))
    print("ordinary", count, "depth", depth, flush=True)


if __name__ == "__main__":
    # A radius slightly greater than 1/sqrt(3).
    case = (578, None, 410, 430, 100)
    for other in (False, True):
        sector(case, other)
    verify()

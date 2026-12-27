"""The strengthened face inequality in MoveHole.md. Same integer conventions as angle_budget."""
from math import isqrt
from angle_budget import S, rt, chord, bisect, heron_min

assert __debug__


def fee(a, b):
    return min(201*(b-S), 9*S+160*(b-S), 305*(rt+1-a))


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
        if max(A,B)<=S+S//10000 and (C<=S+S//10000 or c>=rt+1-S//10000):
            count[2] += 1
            continue
        val = 250*(isqrt(3*heron_min(lo,hi))//S-3*S)
        val -= fee(a,A)+fee(b,B)+fee(c,C)
        if val > 0:
            t = ((a+A)//2, (b+B)//2, (c+C)//2)
            rad = A-t[0]+B-t[1]+C-t[2]
            ch = max(chord(*(t[i:]+t[:i])) for i in range(3))
            # 1.11 times the arc, with the cubic bound up to chord 0.7.
            linear = val-2775*rad
            if ((ch*10 <= 7*S and (linear-1110*ch)*S*S > 51*ch**3)
                    or linear > 1399*ch):
                count[3] += 1
                continue
        count[4] += 1
        for p,q in bisect(lo,hi):
            todo.append((p,q,d+1))
    print("ordinary", count, "depth", depth, flush=True)


if __name__ == "__main__":
    verify()

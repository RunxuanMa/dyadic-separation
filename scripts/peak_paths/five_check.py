"""Exact check for parameter 50. Only the Python standard library is needed."""
import lzma
import json
from pathlib import Path
from five_geometry import (B, W, E, STEPS, ROOT, Structure, target, corners,
                           split, special, vertices)

PATH = Path(__file__).with_name('five_paths.json.xz')
if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")


def leaf(model, box, hint):
    weights = model.vector(hint)
    left, right = weights[1:STEPS+1], weights[STEPS+1:]
    fixed = len(box)//2-1
    tail = 0
    for pos, side in enumerate((left, right)):
        q, best = 0, 0
        for w in side[fixed:]+[2*E]:
            for a in box[2*fixed+pos]:
                best = max(best, w*a*a-q*a*(B-a))
            q += w
        tail += best
    for x in corners(box):
        a,b = x[:2]
        cost = weights[0]*((B-a-b)**2-a*b)
        for j,(s,h) in enumerate(zip(x,x[2:])):
            cost += (left,right)[j%2][j//2]*((s-h)**2-h*(B-s))
        if (cost+tail)*10**16 >= (target(model.t)*ROOT**2-10**35)*B*B:
            return False
    return True


def replay(vertex, proof):
    model = Structure(vertex)
    cal = None
    def walk(box, p):
        nonlocal cal
        if p is None:
            if cal is None:
                cal = model.calibrate()
            assert special(box,cal)
            return 0,1
        assert type(p[0]) == int
        if p[0] == -1:
            assert leaf(model, box, p[1])
            return 1,0
        pieces = list(split(box,p[0]))
        assert len(pieces) == len(p)-1
        counts = [walk(child,q) for child,q in zip(pieces,p[1:])]
        return tuple(map(sum,zip(*counts)))
    return walk([(0,B//2)]*2, proof)


if __name__ == '__main__':
    with lzma.open(PATH,'rt') as file:
        data = json.load(file)
    points = vertices()
    assert len(data) == len(points)
    a, b = 0, 0
    for vertex, proof in zip(points,data):
        x,z = replay(vertex,proof)
        a += x
        b += z
    print(f'Passed {len(points)} phase vertices, {a} strict and {b} corner leaves')

"""Check MatchedSteps using all six directed lattice neighbours, with integers.

Metric coordinates in this test are (2*x, y/alpha).  We never infer
existence of a real contact from a pair of lattice neighbours.
"""
from itertools import product


directions = tuple((i, j) for i, j in product(range(-1, 2), repeat=2)
                   if i*i+i*j+j*j == 1)
assert len(directions) == 6


def check(d):
    def occupied(i, j):
        return j <= i//d

    patch = {(i, j) for i in range(-d, d*d+1) for j in range(d+1)
             if occupied(i, j)}
    assert len(patch) == (d+1)*(d*d+2)//2
    for j in range(-2*d, 2*d+1):
        # Signs of v . step = -(2*i+j)/2 - alpha*j/4,
        # computed at both endpoints of a rational alpha enclosure.
        visible = {(a, b) for a, b in directions if occupied(d*j+a, j+b)}
        positive = set()
        for a, b in visible:
            values = [-20*(2*a+b) - t*b for t in (8, 9)]
            assert max(values) < 0 or min(values) > 0
            if max(values) > 0:
                positive.add((a, b))
        assert positive == {(0, -1)}
    boundary = 0
    for i, j in patch:
        for a, b in directions:
            x, y = i+a, j+b
            if not occupied(x, y) or (x, y) in patch:
                continue
            boundary += 1
            # 4 * (1/2,-alpha).step, alpha^2 = 3/4.
            assert 2*a+b-3*b >= 2
            # (-step) . (-4,6) minus 2 units for alignment errors.
            for t in (8, 9):
                assert 20*(2*a+b)-6*t*b-20 > 0
    return len(patch), boundary, 4*d+1


if __name__ == "__main__":
    cases = [check(d) for d in (*range(1, 35), 45, 68, 101, 130)]
    print(len(cases), "blocks")
    print(*map(sum, zip(*cases)), "sites, outward edges, row ends")

"""Finite checks for FrontLevels. All arithmetic is exact."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def layers(path, resolution):
    counts = Counter()
    for x, y in zip(path, path[1:]):
        for j in range(min(x, y), max(x, y)):
            counts[j] += 1 if y > x else -1
    return tuple(Q(counts[i]) for i in range(resolution))


def verify_telescoping():
    cases = 0
    for walk in product(range(5), repeat=6):
        net = layers(walk, 4)
        assert net == layers((walk[0], walk[-1]), 4)
        # Only steps 0, 2, 4 are directed horizontal, others are slant segments.
        if any(walk[i] > walk[i + 1] for i in (0, 2, 4)):
            continue
        positive = [sum(layers(walk[i:i + 2], 4)[j] for i in (0, 2, 4))
                    for j in range(4)]
        assert sum(abs(x - y) for x, y in zip(net, positive)) <= sum(
            abs(walk[i] - walk[i + 1]) for i in (1, 3)
        )
        cases += 1
    return cases


def verify_ramps():
    cases = 0
    for sizes in product(range(1, 7), repeat=3):
        resolution = 60
        y = 0
        histogram = [Q(0)] * resolution
        cost = Q(0)
        for size in sizes:
            delta = (resolution - 2 * y) // size
            for i in range(size):
                b = y + delta
                for k in range(min(y, b), max(y, b)):
                    histogram[k] += Q(abs(delta), resolution)
                cost += Q(delta, resolution) ** 2
                y = b
        assert y == resolution
        assert min(histogram) == max(histogram) == cost
        assert cost == sum(Q(1, s) for s in sizes)
        cases += 1
    return cases


def verify_two_sides():
    # h^2=(31-7 sqrt(13))/18. Compare both rational coefficients.
    ratios = {sum(Q(1, s) for s in sizes)
              for L in (1, 3, 5) for sizes in product(range(1, 7), repeat=L)}
    answers = [(x, y) for x in ratios for y in ratios
               if -7 * x == -7 and 31 * x + 18 * y == 49]
    assert answers == [(1, 1)]
    return len(ratios) ** 2


if __name__ == "__main__":
    print(verify_telescoping(), verify_ramps(), verify_two_sides())

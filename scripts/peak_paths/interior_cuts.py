"""Integer regressions for InteriorCuts. The proof does not use sampled optima."""

from bisect import bisect_left
from collections import Counter, defaultdict, deque
from itertools import combinations_with_replacement, product
from random import Random


def wall_tests():
    # Three simultaneous step groups. The time vertices of a group in
    # consecutive slots shift by -1. Exclude all step-boundary ties here.
    marks = (0, 16, 32)
    left = tuple(t - 6 for t in marks)
    right = tuple(t + 5 for t in marks)
    far_times = {t: gap for gap in range(2)
                 for t in range(right[gap]+1, left[gap+1])}
    paths = solo = outer = split = 0
    for h in (1, 2, 3, 4):
        def labels(cuts):
            barriers = [x+i for i, x in enumerate(cuts)]
            result = []
            for t in marks:
                if any(x in (t-2, t, t+2) for x in barriers):
                    return None
                result.append(tuple(bisect_left(barriers, t+d)
                                    for d in (-2, 0, 2)))
            return tuple(result)

        for cuts in combinations_with_replacement(range(-8, 41), h):
            charges = labels(cuts)
            if charges is None:
                continue
            if cuts[0] < -6 or cuts[-1] > 37:
                assert all(x > 0 for x in charges[0]) or all(
                    x < h for x in charges[-1])
                outer += 1
                continue
            paths += 1
            stripped = tuple(right[far_times[t]] if t in far_times else t
                             for t in cuts)
            assert sorted(stripped) == list(stripped)
            assert charges == labels(stripped)
            if not any(t in far_times for t in cuts):
                continue
            for assignment in product(*(sorted(set(q)) for q in charges)):
                assert list(assignment) == sorted(assignment)
                for i, t in enumerate(cuts):
                    if t not in far_times:
                        continue
                    r = far_times[t] + 1
                    assert sum(x <= i for x in assignment) == r
                    new = []
                    for l in range(h):
                        p = sum(x <= l for x in assignment)
                        if i == l:
                            new.append(t)
                        elif p == 0 or (p < 3 and p == r and l > i):
                            new.append(left[p])
                        else:
                            new.append(right[p-1])
                    assert new == sorted(new)
                    assert labels(new) == tuple((x, x, x) for x in assignment)
                    solo += 1
                    split += any(q[0] != q[-1] for q in charges)
    assert 0 < split < solo
    return paths, solo, outer, split


def thin_arcs(arcs, fixed):
    """Remove cycles from the non-forced part of a directed multigraph."""
    active = set(range(len(arcs)))
    while True:
        edges = defaultdict(list)
        degree = Counter()
        for v in sorted(active-fixed):
            x, y = arcs[v]
            degree[x] += 0
            degree[y] += 1
            edges[x].append((y, v))
        todo = deque(x for x in degree if degree[x] == 0)
        while todo:
            x = todo.popleft()
            del degree[x]
            for y, v in edges[x]:
                degree[y] -= 1
                if degree[y] == 0:
                    todo.append(y)
        if not degree:
            return active
        prev = {arcs[v][1]: (arcs[v][0], v) for v in sorted(active-fixed)
                if arcs[v][0] in degree}
        x = min(degree)
        visited = set()
        while x not in visited:
            visited.add(x)
            x = prev[x][0]
        start = x
        while True:
            x, v = prev[x]
            active.remove(v)
            if x == start:
                break


def matching_tests():
    rng = Random(117)
    retained = supplied = count = original = 0
    for d in range(2, 7):
        for _ in range(40):
            ntypes, size = 3, 192
            n = size * ntypes
            types = list(range(ntypes))*size
            rng.shuffle(types)
            costs = [rng.randint(0, 17) for i in range(ntypes)]
            labels = [rng.randrange(d) for i in range(n)]
            arcs = list(zip(labels, labels[1:]+labels[:1]))
            # Each vertex of the multigraph is a near-near constraint.
            # Each arc is a path. Additional occurrences below use new pairs.
            perm = list(range(n))
            rng.shuffle(perm)
            mandatory = {rng.randrange(n)}
            requests = []
            for i in range(n):
                requests.append((i, perm[i]))  # near to far
                if rng.randrange(3) == 0:
                    requests.append((i, rng.randrange(n)))
            fixed = mandatory | {x for x, y in requests if y in mandatory}
            keep = thin_arcs(arcs, fixed)
            assert fixed <= keep
            assert Counter(arcs[v][0] for v in keep) == Counter(
                arcs[v][1] for v in keep)
            assert len(keep) <= d * len(fixed)
            # Keep near matches exactly on the selected paths. Use a new
            # solo donor for each far occurrence outside the mandatory list.
            uses = Counter(types[v] for v in keep-mandatory)
            outgoing = Counter()
            incoming = Counter()
            for e, (x, y) in enumerate(requests):
                if x in keep:
                    outgoing[e] += 1
                if y in mandatory:
                    incoming[e] += 1
                elif x in keep:
                    incoming[e] += 1
                    uses[types[y]] += 1
                    supplied += 1
            assert outgoing == incoming
            budget = Counter(types[v] for v in range(n) if v not in mandatory)
            assert all(uses[t] <= budget[t] for t in range(ntypes))
            assert sum(costs[t]*(budget[t]-uses[t]) for t in range(ntypes)) >= 0
            count += 1
            original += n
            retained += len(keep)
    return count, original, retained, supplied


def main():
    print("interior paths / isolated cuts / end tests / split tests", *wall_tests())
    print("graphs / paths / kept paths / single requests", *matching_tests())


if __name__ == "__main__":
    main()

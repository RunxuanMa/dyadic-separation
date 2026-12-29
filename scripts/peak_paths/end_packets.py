"""Integer checks for EndPackets, independent of the limiting estimates."""

from bisect import bisect_left
from collections import defaultdict
from itertools import combinations_with_replacement, product
from random import Random

from packet_cuts import grid

assert __debug__


def packet_checks(b, h, exponent, rng):
    M, k, N, E, Z, T, H = grid(b, h, exponent)
    base = rng.randrange(N)
    other = (T*base) % N
    origins = [base, other, base+Z+1, other+Z+T, base-T-2,
               other-1-2*T, (base+other)//2]
    L = 5
    nodes = edges = total = largest = 0
    for D in (1, 3, 10, 20):
        R = D*k
        labels = {}
        # Lift to x=k*m-M*n, y=k*m+M*n.  Then y=Tx (mod N).
        for i, a in enumerate(origins):
            for j, c in enumerate(origins):
                for m in range((a+c-2*R)//(2*k), (a+c+2*R)//(2*k)+1):
                    for n in range((c-a-2*R)//(2*M), (c-a+2*R)//(2*M)+1):
                        x, y = k*m-M*n, k*m+M*n
                        if abs(x-a) > R or abs(y-c) > R:
                            continue
                        assert (T*x-y) % N == 0
                        labels[x % N] = i, j
        nodes += len(labels)
        link = defaultdict(set)
        for x in labels:
            assert T*x % N in labels
            link[x].add(T*x % N)
            for j in range(-2, 3):
                seen = set()
                for d in range(-L, L+1):
                    y = (x + j*Z+d) % N
                    if y in labels:
                        assert labels[y][1] not in seen
                        seen.add(labels[y][1])
                        edges += 1
                        link[x].add(y)
        # Before introducing the clique, lifted labels including parity
        # can never belong to two different samples in one component.
        def components(check_parity):
            remaining = set(labels)
            sizes = []
            while remaining:
                root = remaining.pop()
                marked = set()
                records = {}
                todo = [(root, 0)]
                while todo:
                    x, p = todo.pop()
                    if (x, p) in marked:
                        continue
                    marked.add((x, p))
                    remaining.discard(x)
                    if check_parity:
                        key = labels[x], p
                        assert records.setdefault(key, x) == x
                    for y in link[x]:
                        todo.append((y, p ^ (y == T*x % N)))
                sizes.append(len({x for x, p in marked}))
            return sizes

        before = components(True)
        join = set()
        for a in origins[:4]:
            arc = {(a+d) % N for d in range(L+1)} & labels.keys()
            assert len(arc) <= len(origins)
            join.update(arc)
        for x in join:
            link[x].update(join)
        after = components(False)
        assert max(after) <= max(1, len(join))*max(before)
        total += len(after)
        largest = max(largest, max(after))
    return nodes, edges, total, largest


def path_checks():
    # An integer model with distances in time, not in slots.
    # The individual tests use the increasing adjusted boundaries n_i+i.
    marks = (0, 18)
    L, lo, hi = 4, -10, 28
    count = subsets = split = singles = 0
    for h in range(1, 5):
        def charges(cuts):
            b = [v+i for i, v in enumerate(cuts)]
            if any(x in b for t in marks for x in (t, t+3)):
                return None
            return tuple((bisect_left(b, t), bisect_left(b, t+3))
                         for t in marks)

        for cuts in combinations_with_replacement(range(lo, hi+1), h):
            assigned = charges(cuts)
            if not assigned:
                continue
            count += 1
            chunks = []
            for x, i in sorted([(x, i) for i, x in enumerate(cuts)]
                               + [(t, -1) for t in marks]):
                if not chunks or x-chunks[-1][-1][0] > L:
                    chunks.append([])
                chunks[-1].append((x, i))
            marked = set()
            free = []
            for chunk in chunks:
                idx = {i for x, i in chunk}
                if -1 in idx:
                    marked |= idx-{-1}
                else:
                    free.append(idx)
            pieces = free + ([marked] if marked else [])
            subsets += (1 << len(pieces))-1
            if any(a != b for a, b in assigned):
                split += (1 << len(pieces))-1

            def replay(keep, with_marks):
                # The outer bounds can be tight at the original height.
                # Insertions in the model only test room and step charges.
                for choice in product(*(sorted(set(s)) for s in assigned)):
                    new = list(cuts)
                    gap = [sum(t < x for t in marks) for x in cuts]
                    if not with_marks:
                        gap = [sum(p <= i for p in choice) for i in range(h)]
                    for i in range(h):
                        if i in keep:
                            continue
                        r = gap[i]
                        a = marks[r-1] if r else lo
                        b = marks[r] if r < len(marks) else hi
                        a = max([a]+[cuts[j] for j in keep if j < i])
                        b = min([b]+[cuts[j] for j in keep if j > i])
                        assert b-a >= L
                        # Choose a buffered position against the marks.
                        pos = max(a, marks[r-1]+4) if r else a
                        assert pos <= b
                        if r < len(marks):
                            assert pos < marks[r]-3
                        new[i] = pos
                    assert new == sorted(new)
                    assert charges(new) == (assigned if with_marks else
                                            tuple((x, x) for x in choice))
                    if with_marks:
                        break

            for mask in range(1, 1 << len(pieces)):
                use = set().union(*(part for j, part in enumerate(pieces)
                                    if mask >> j & 1))
                replay(use, bool(marked & use))
            for chunk in free:
                for i in chunk:
                    # At a new height, leave L extra steps on both ends
                    # or require their availability at this height.
                    if lo+L <= cuts[i] <= hi-L:
                        replay({i}, False)
                        singles += 1
    return count, subsets, split, singles


if __name__ == "__main__":
    rng = Random(118)
    grids = [packet_checks(b, h, j, rng)
             for b, h in [(5, 4), (19, 12)] for j in (11, 13, 15)]
    print("grids, nodes, time edges, components, largest", len(grids),
          *map(sum, zip(*(r[:3] for r in grids))), max(r[3] for r in grids))
    print("paths, subsets, with splits, single uses", *path_checks())

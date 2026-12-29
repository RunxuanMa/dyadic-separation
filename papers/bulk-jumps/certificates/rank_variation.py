"""Independent finite checks for RankVariation and CompactPorts."""
from itertools import product


def variation():
    arrays = near_sharp = 0
    # Two Q columns, with halos at Q=0. Use sums, so no rounding occurs.
    # Each state stores three horizontal components and two B values.
    states = tuple(product((-1, 0, 1), repeat=5))
    for a, b in product(states, repeat=2):
        if not all(b[k-1] <= a[k] for k in (1, 2)):
            continue
        if not all(b[k] >= a[k] for k in (3, 4)):
            continue
        du = sum(b[1:3]) - sum(a[1:3])
        da = 2 * du + sum(b[3:]) - sum(a[3:])
        assert du <= b[2] - b[0] and da >= 2 * du
        arrays += 1
        near_sharp += du == 2 and da == 4
    assert near_sharp
    return arrays, near_sharp


def cuts():
    words = obligations = 0
    # Strict levels near thresholds 1 and 4. The crossings at just one
    # of these levels must meet every high-to-low subinterval.
    for seq in product(range(5), repeat=7):
        total_drop = sum(max(0, a-b) for a, b in zip(seq, seq[1:]))
        seams = [{i for i in range(6) if seq[i] > k >= seq[i+1]} for k in (1, 2, 3)]
        best = min(seams, key=len)
        assert 3 * len(best) <= total_drop
        for i, a in enumerate(seq):
            for j in range(i+1, 7):
                if a == 4 and seq[j] <= 1:
                    assert any(i <= k < j for k in best)
                    obligations += 1
        words += 1
    return words, obligations


def clipped():
    examples = 0
    for left, right, mid in product(range(-2, 3), repeat=3):
        for ql, qr in product(range(4), repeat=2):
            signed = qr * right - ql * left - (qr - ql) * mid
            adverse = qr * max(0, mid-right) + ql * max(0, left-mid)
            absolute = qr * abs(right-mid) + ql * abs(mid-left)
            assert absolute == signed + 2 * adverse
            # Test all integer functions with Lipschitz constant 1,
            # including nonmonotone ones, up to an additive constant.
            for slopes in product(range(-1, 2), repeat=4):
                value = [sum(slopes[:k]) for k in range(5)]
                cost = qr * (value[right+2] - value[mid+2]) - ql * (value[left+2] - value[mid+2])
                assert abs(cost) <= absolute
                examples += 1
    return examples


if __name__ == "__main__":
    print("array pairs, sharp boundary terms:", variation())
    print("level words, all required intervals:", cuts())
    print("two-mouth inequalities:", clipped())

"""Cross-check the two torus fields in TwoOpen.md, on physical index pairs."""

from math import gcd

assert __debug__


def check(M, k, q):
    assert M * M < 3 * k * k
    g = gcd(M, k)
    N = 2 * M * k // g
    H = g * q
    m = 1741 * k // 250
    ix = M // 2
    ly = k // 2
    ix += (ix + ly) % 2
    r = (ix, ly)

    def pt(i, l):
        return i % (2 * M), l % (2 * k)

    def P(z):
        i, l = z
        return pt(i + 1, l + 1)

    def Q(z):
        i, l = z
        return pt(i + 1, l - 1)

    def W(z):
        i, l = z
        return pt(i + 2, l)

    def J(z):
        i, l = z
        return pt(i, -l)

    def neg(z):
        i, l = z
        return pt(-i, -l)

    # Build the torus by actual P steps. No phase change formula here.
    layer = {}
    for h in range(g):
        z = pt(2 * h, 0)
        for b in range(N):
            assert z not in layer
            layer[z] = h, b
            z = P(z)
        assert z == pt(2 * h, 0)
    assert len(layer) == 2 * M * k
    costs = [[] for _ in range(g)]
    down = {}
    up = {}
    strip = {}
    for a in range(-H + 1, H):
        v = H - abs(a)
        z = pt(ix + 2 * a, ly)
        h, b = layer[z]
        costs[h].append((b, v))
        down[z] = v
        for t in range(m):
            z = P(z)
            assert z not in strip
            strip[z] = -v
        up[z] = v
    assert sum(down.values()) == H * H
    # All field values in units 1/(2N).
    raw = {}
    for z, (h, b) in layer.items():
        raw[z] = sum(v * (2 * ((b - c - 1) % N) - N + 1) for c, v in costs[h])
    shift = max(abs(raw[W(z)] - raw[z]) for z in layer)
    assert shift <= 8 * N
    assert all(sum(v for b, v in c) == H * H // g for c in costs)

    def field(z):
        return raw[z] + 8 * N * strip.get(z, 0)

    def odd(z):
        return field(z) - field(neg(z))

    def deleted(z):
        x, y = z
        return (min(x, 2 * M - x), min(y, 2 * k - y)) in down

    assert all(not deleted(z) or z[0] % (2 * M) != 0 for z in layer)
    for z in layer:
        assert raw[P(z)] - raw[z] == 2 * H * H // g - 2 * N * down.get(z, 0)
        assert strip.get(P(z), 0) - strip.get(z, 0) == up.get(z, 0) - down.get(z, 0)
        assert abs(strip.get(W(z), 0) - strip.get(z, 0)) <= 1
        i, l = z
        if i % M == 0:
            assert odd(z) + odd(J(z)) == 0
        if l % k == 0:
            assert odd(z) - odd(J(z)) == 0
        assert abs(odd(W(z)) - odd(z)) <= 32 * N
        if not deleted(z):
            if not deleted(P(z)):
                assert odd(P(z)) - odd(z) >= 4 * H * H // g
            if not deleted(Q(z)):
                assert odd(J(Q(z))) - odd(J(z)) >= 4 * H * H // g
    print(M, k, g, q, len(layer), len(down), shift, flush=True)


if __name__ == "__main__":
    check(71, 41, 3)
    check(154, 89, 7)
    check(2 * 154, 2 * 89, 7)
    check(3 * 154, 3 * 89, 3)
    check(4 * 71, 4 * 41, 3)
    check(168, 97, 7)

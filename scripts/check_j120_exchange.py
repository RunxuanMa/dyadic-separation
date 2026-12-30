"""Rational checks in J120-exchange-zh.md. No packing data are used."""

from fractions import Fraction as Q


def check():
    # All bounds are strict. pi uses the classical bounds 3.14159 < pi < 3.14160.
    L = Q("9.643434")
    D = (L + 1) / 2
    al, ah = Q(".8660254"), Q(".8660255")
    sl, sh = Q("1.4142135"), Q("1.4142136")
    pl, ph = Q("3.14159"), Q("3.14160")
    assert 4 * al**2 < 3 < 4 * ah**2 and sl**2 < 2 < sh**2
    assert 1 < 3 * Q(".57736") ** 2
    assert 1 > 3 * (1 - Q(".423")) ** 2
    assert 4 * D**2 / al - 120 < Q("10.808")
    assert pl / (4 * ah) > Q(".9068") and ph / (4 * al) < Q(".907")
    assert 4 * (Q("39.82") / 4 + 1) ** 2 > 480
    assert Q("10.808") + 1 + Q(".0932") * Q(".57736") * Q("39.82") < 14
    assert (Q(".907") / 24 + Q(".0932") / 6) * Q("39.82") < Q("2.13")

    # log(1+sqrt(2)) = 2 atanh(sqrt(2)-1).
    def series(t):
        return 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(10))

    t = sh - 1
    assert 2 * D * series(sl - 1) / ah > Q("10.83")
    assert 2 * D * (series(t) + 2 * t**21 / (21 * (1 - t**2))) / al < Q("10.84")
    assert 1 / (2 * sl * D * al) < Q(".077")

    r, c = Q("2.32"), Q(".34")
    U = r - c
    H = Q("1.578")
    Z = Q(".646")
    assert U > 1 + Q(".578") and c + Q(".578") < Q("9.49") / 2
    assert U > 1 + Q(".423")
    assert pl / ah > Q("3.62") and pl * Q(".422") ** 2 / ah > Z
    assert Q(".422") < 1 - Q(".57736") and Q(".422") * 2 / 3 < Q(".282")
    assert (U + Q(".13")) ** 2 > U**2 + Q(".5")
    a = Q("10.84")
    m = Q("3.62")
    b = 14 - 2 * Z
    assert b > m and U + Q(".13") > H
    assert 2 * a * r / U > (m + 2 * m * b * U / (2 * a * c)) / H
    cost = (
        a * (c * r + r * H**2 / U)
        + Q("2.13")
        + Z * Q(".282")
        + (b - m) ** 2 * U / (4 * a * c)
        + m * (U + Q(".13") - H)
    )
    low = (Q("10.83") - Q(".077") * r**2) * r**2
    slope = 2 * Q("10.83") * r - 4 * Q(".077") * r**3
    assert low - cost > Q(".55") > L * Q(".05")
    assert slope - 14 > Q("32.4") > L * Q("3.35")
    print("Excess > .55 and radial slope > 32.4 before normalization.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Re-enable assertions.")
    check()

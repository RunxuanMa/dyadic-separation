"""Exact piecewise affine checks for AllPressure. Based on inner_gate.py. No geometric assertions tested."""
from fractions import Fraction as Q

D, beta, lam = Q(889, 1000), Q(0), Q(127, 1000)
alpha, t = Q(51, 100), Q(105, 1000)
zeta = Q(1, 100000)
kappa = zeta/10
edge, middle, flip = Q(55, 1000), Q(71, 1000), Q(114, 1000)
corner = Q(3, 28)  # -1+4z = -4/7
cap = Q(14, 100)
joint = (cap+zeta/2)/2
assert D == 7*lam and flip == 2*lam-cap
assert zeta < edge < joint < middle < corner < flip < lam
assert -Q(1, 2)+4*lam == Q(1, 125)
assert -Q(4, 7)+4*lam < 0
assert -Q(4, 7)+D-3*lam < 0
assert D < 1
assert alpha < Q(4, 7)
tests = []


def check(kind, z, w, method, amp):
    u = w-z
    k = D-2*z-w
    assert 0 <= u <= z-zeta/2 and 7*w < 1 and w <= cap
    assert (4*w if kind == "high" else (3*z+5*w)/2) <= k
    assert 4*z >= w and 8*z >= 2*z+kappa and 6*z+2*kappa < 1
    assert 4*z+w < 1
    assert -1+4*z+(1+t)/2-1+w <= -Q(4, 7)
    assert amp == min(-1+4*z, -Q(4, 7))
    A0 = max(amp, -1+2*z+w)
    # A0 = amp on these pieces.
    assert A0 == amp
    vals = {
        "one port": amp+u+k,
        "root 1 squared": amp+u+k-beta,
        "root 2 squared": 1+2*amp+3*u-z-beta,
    }
    if method == "direct":
        assert 8*z+w < 1
        vals.update(direct=-1+6*z+k)
    else:
        # General sparse gaps and the explicit disk and amplitude terms.
        vals.update(disks=-1+3*z+k, shifts=-1+2*z+w+k,
                    dirty=-Q(4, 3)+16*z/3+k, height=amp+u+k,
                    surface=-1-2*z+u+k)
        if kind == "high":
            N = 2*z
        else:
            vals.update(short=-1+2*z+w+t+k,
                        short_surface=-1-2*z+u+k,
                        short_square=-2+8*z+(1+t)/2+w+u-beta)
            if method == "turn":
                vals.update(turn=2*Q(-1)+3*alpha/2+Q(1, 2)+u+k,
                            local=-2+12*z+k, row=-1+6*z-t+k)
                N = (1-alpha)/2+u
            else:
                N = (1-t)/2+u
            assert N >= 2*z
        if method == "linear":
            vals.update(linear=-Q(3, 4)+2*z+k)
        else:
            vals.update(hoelder=-Q(8, 9)+8*z/9+5*N/9+k)
    for key, value in vals.items():
        tests.append((value, key, kind, method, z, w))


def run():
    # Both endpoint choices on every closed interval. Check the switch
    # twice when a neighboring interval uses a different estimate.
    pieces = [
        (zeta, Q(1, 50), "direct"), (Q(1, 50), edge, "direct"), (edge, joint, "turn"),
        (joint, middle, "turn"), (middle, corner, "linear"),
        (corner, flip, "linear"), (flip, lam, "hoelder")
    ]
    for x, y, method in pieces:
        for z in (x, y):
            a = -1+4*z if y <= corner else -Q(4, 7)
            check("high", z, z, "direct" if y <= Q(1, 50) else "hoelder", a)
            w = 2*z-zeta/2 if y <= joint else (cap if y <= flip else 2*lam-z)
            check("low", z, w, method, a)
    print(len(tests), "exact endpoint tests")
    print("largest exponent before logs and buffers", max(tests))
    assert all(x[0] <= -Q(1, 2000) for x in tests)
    assert 3*kappa < Q(1, 10000)


if __name__ == "__main__":
    run()

    k = Q('.508')
    for z in [lam, Q('.136')]:
        amp = -Q(4,7)
        t2 = Q('.081')
        assert max(amp+k, 1+2*amp-z, -2+9*z+(1+t2)/2)<-Q('.003')
    for v in [Q('.272'),Q('.444')]:
        b = v+zeta
        r = 1-v
        assert Q('.432')-v<v
        assert 2*b-Q('.864')+amp+k < -Q('.003')
        size = max(1+r, 2*b+k)
        work = max(b+amp+k,2*amp+2-Q('.864'))
        assert -2+size+work < -Q('.06')
        assert -Q(8,9)+4*(Q('.864')+amp)/9+5*b/9+k < -Q('.004')
        assert amp+1 < k
    print('inner and anchored intervals checked')

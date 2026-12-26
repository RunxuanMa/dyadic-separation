"""Integer bounds for the periodic primitive in papers/square/VacancyScore.md."""
from fractions import Fraction as F
from math import isqrt

assert __debug__
# All grid values use integer units of 1/S.
S = 10**15
H, K, G = 512, 24, 128
L = 900
pi_0 = 3141592653589793
s_0 = 1732050807568877
assert s_0*s_0 < 3*S*S < (s_0+1)**2


def atan_1(x):
    p = sum(F((-1)**i, (2*i+1)*x**(2*i+1)) for i in range(16))
    return p, p+F(1, 33*x**33)


lo, hi = atan_1(5)
low, high = atan_1(239)
assert pi_0 < S*(16*lo-4*high) < S*(16*hi-4*low) < pi_0+1


def cosine(p, q):
    # cos(2 pi p/q), with absolute error at most 100/S.
    p %= q
    t = 2*min(p, q-p)
    v = S
    for j in range(30, 0, -2):
        v = S - (v*(pi_0*t)**2)//((S*q)**2*j*(j-1))
    return min(S, max(-S, v))


def rad(i, j, den):
    return isqrt((i*i+j*j)*S*S//(den*den))


# The pure coordinate part, using positive quadrature masses of sum one.
a0 = ac = mean = 0
for i in range(1, 2*H, 2):
    for j in range(1, 2*H, 2):
        w = rad(i, j, 2*H)*(2*H-j)
        a0 += w
        if i < H:
            ac += 2*w
        mean += w*(2*H-i)
a0, ac, mean = F(a0, H**3*S), F(ac, H**3*S), F(mean, H**4*S)
ep = F(1, H)
pure_center = F(16, 3)*(ac-mean)
pure_rise = F(16, 3)*(a0-ac)


# Integrals of K_0(x,y) = xy/(x^2+y^2)^(3/2) via mixed differences of -r.
R = [[rad(i, j, H) for j in range(H+1)] for i in range(H+1)]
W = [[R[i][j+1]+R[i+1][j]-R[i][j]-R[i+1][j+1]
      for j in range(H)] for i in range(H)]
cos_H = [cosine(i, 2*H) for i in range(2*H)]
indices = range(1, K+1)
V = {m: [S-cos_H[m*(2*i+1) % (2*H)] for i in range(H)] for m in indices}
U = {m: [sum(x*y for x, y in zip(row, V[m])) for row in W] for m in indices}
# The approximated cosine coefficients, scaled by S.
entries = []
error = F(0)
for m in indices:
    for n in indices:
        t = sum(x*y for x, y in zip(U[m], V[n]))
        integ = F(t, S**3)
        assert 0 <= integ <= 3
        dev = F(4*(m+n), H) + F(16*H*H+1000, S)
        den = (m*m-3*n*n)*(m*n)**2
        for sign in (1, -1):
            def factor(sp, pi):
                return -2*F((m*m-n*n)*sp-sign*2*m*n*S, den*sp)*F(S, pi)**4
            fs = [factor(sp, pi) for sp in (s_0, s_0+1)
                  for pi in (pi_0, pi_0+1)]
            c = int(S*integ*fs[0])
            entries.append((m, sign*n, c))
            e = max(abs((integ+u*dev)*f - F(c, S)) for f in fs for u in (-1, 1))
            error += F(int(e*S)+1, S)

# Tail through L, using 1/sqrt(3) < 578/1000.
total = 0
for m in range(1, L+1):
    for n in range(K+1 if m <= K else 1, L+1):
        num = 4*max(1000*abs(m*m-n*n), 1156*m*n)
        den = 1000*abs(m*m-3*n*n)*(m*n)**2
        total += num*S//den + 1
tail = F(8, 1000)*(F(total, S)+F(24, L)+F(40, L//3))
error += tail
norm = F(sum(abs(c) for _, _, c in entries), S)
mix_center = F(sum(c*(-1 if (m+n) % 2 else 1) for m, n, c in entries), S)
center_lo = pure_center-F(32, 3)*ep+mix_center-error
center_hi = pure_center+F(32, 3)*ep+mix_center+error
rise_hi = pure_rise+F(32, 3)*ep+norm-mix_center+2*error

# Only simultaneous reversal of both arguments is needed for symmetry.
cos_G = [cosine(i, G) for i in range(G)]
lip = F(22, 7*G*S)*sum((m+abs(n))*abs(c) for m, n, c in entries)
peak = 0
for i in range(G//2+1):
    for j in range(-G//2, G//2):
        x = max(0, 2*abs(i)-1)
        y = max(0, 2*abs(j)-1)
        pure = F(7, 60*G*G)*(3*x*x+y*y)
        val = sum(c*cos_G[(m*i+n*j) % G]*(-1 if (m+n) % 2 else 1)
                  for m, n, c in entries)
        peak = max(peak, mix_center-F(val, S*S)-pure)
drop_hi = peak+lip+norm*F(100, S)+2*error
for name, number in [('tail', tail), ('error', error), ('norm', norm),
                     ('lip', lip), ('peak', peak), ('center_lo', center_lo),
                     ('center_hi', center_hi), ('rise_hi', rise_hi),
                     ('drop_hi', drop_hi)]:
    print(name, float(number))
# Wall exclusion in papers/paths/Endpoint.md. Both quadratures in each
# difference have an absolute error of at most ep.
assert a0-mean-2*ep > F(126, 1000)
assert ac-mean-2*ep > -F(72, 1000)
assert norm+error < F(67, 1000)
# Upper comparison at the start of the increasing arc in WholePeak §7.
assert pure_center+F(32, 3)*ep < -F(336, 1000)
assert error < F(803, 100000)
assert -F(37, 100) < center_lo < center_hi < -F(31, 100)
assert rise_hi < F(114, 100)
assert drop_hi < F(30, 1000)

# The last inequalities in Sections 1 and 4.
s_low, s_high = F(s_0, S), F(s_0+1, S)
w_low, w_high = 1-1/s_low, 1-1/s_high
L_low = 5*w_low-2
assert 0 < L_low and 1-s_high*(5*w_high-2)/4 > 0
a_low = F(416, 100)
assert (F(57, 10)-s_high)/(1-s_low*L_low/4) > a_low
assert 20*(6-L_low*a_low)-a_low < 107
assert 4*(4-(4*w_low-1)*a_low) < F(452, 100)
assert 4/(4*w_low-1) < F(58, 10)
pref = F(41, 1000)
assert 3*s_high/128 < pref
assert pref * (F(37, 100)*F(58, 10) + F(114, 100)*F(452, 100)) < F(3, 10)
assert pref * (-F(31, 100)*a_low + F(3, 100)*107) < F(8, 100)
print("Center loss below 0.30, other matched gains below 0.08.")

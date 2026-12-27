"""Upper certificate for Phi(center)-min Phi. See CenterWeight, Section 4."""
import center as c
from fractions import Fraction as F

assert __debug__
K, G, L = 32, 192, 900
S = c.S
c.K, c.H = K, 1024
v = c.entries()
entries = []
err = F(0)
for m in range(1, K+1):
    for n in range(1, K+1):
        I = F(v[m,n]+v[n,m], S)
        dev = (F((10+8*m)**2+(10+8*n)**2, 24*c.H**2)
               + F(2000*c.H+4, S))
        assert I > dev
        for sign in (-1, 1):
            def factor(pi, root):
                return (-2*F((m*m-n*n)*root-sign*2*m*n*S,
                              (m*m-3*n*n)*(m*n)**2*root)*F(S, pi)**4)
            bounds = [factor(pi, root)*(I+t*dev)
                      for pi in (c.P, c.P+1) for root in (c.R, c.R+1)
                      for t in (-1, 1)]
            b = int(S*(min(bounds)+max(bounds))/2)
            err += F(1+int(S*max(abs(x-F(b,S)) for x in bounds)), S)
            entries.append((m, sign*n, b*(-1 if (m+n)%2 else 1)))

# As in VacancyScore, formula (17). Both coordinates are offsets from 1/2.
left = 0
for m in range(1, L+1):
    for n in range(K+1 if m <= K else 1, L+1):
        num = 4*max(1000*abs(m*m-n*n), 1156*m*n)
        den = 1000*abs(m*m-3*n*n)*(m*n)**2
        left += S*num//den + 1
tail = F(8, 1000)*(F(left, S)+F(24, L)+F(40, L//3))
err += tail

# Bound a bilinear interpolation error by second derivatives on each axis.
curv = sum((m*m+n*n)*abs(b) for m,n,b in entries)
interp = (F(44, 7)**2*F(curv, S)+F(32,3)*F(35,100))/(8*G*G)
tab = [c.cosine(i, G) for i in range(G)]
center = sum(b for m,n,b in entries)
peak = F(0)
for i in range(G//2+1):
    row = [0]*G
    for m,n,b in entries:
        row[n%G] += b*tab[(m*i)%G]
    sinrow = [0]*G
    for m,n,b in entries:
        sinrow[n%G] += b*tab[(m*i-G//4)%G]
    use = range(-K,K+1)
    for j in range(-G//2,G//2):
        val = sum(row[n%G]*tab[(n*j)%G]-sinrow[n%G]*tab[(n*j-G//4)%G]
                  for n in use)
        pure = F(7,15*G*G)*(3*i*i+j*j)
        peak = max(peak,F(center,S)-F(val,S**3)-pure)
rounding = F(500*sum(abs(b) for m,n,b in entries), S*S)
bound = peak+interp+2*err+rounding
print("peak",float(peak),"tail",float(tail),"err",float(err),
      "interpolation",float(interp),"ceiling",float(bound))
assert bound < F(13, 1000)

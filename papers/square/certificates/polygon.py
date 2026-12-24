from fractions import Fraction as F
for m in range(7, 21):
    x, y = F(44, 7*m), F(6, m)
    l = 1/(1-y*y/2+y**4/24)
    u = 1/(1-x*x/2+x**4/24-x**6/720)
    def A(j, r):
        return sum(r**(i//2) for i in range(1, j+1))
    for a in range(1, m):
        for b in range(1, m-a+1):
            P, Q = A(a, l), A(b, l)
            if max(0, A(a+b, u)-P-Q)**2 >= 2*P*Q:
                raise ValueError((m,a,b))
print("PASS: strict subadditivity for 7 through 20")

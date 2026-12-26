# Verifying the angular and wall inequalities

This is the finite part of [WeightedSurface §2](WeightedSurface.md). It proves the local estimates for every shape, wall step and pair of orientations, including limiting and reflected shapes. No assumption that a computed optimum is exact is needed.

From the repository root run, with a C++17 compiler supporting signed 128-bit integers and arithmetic right shifts,

~~~sh
cd scripts/weighted_flux
g++ -std=c++17 -O3 check.cpp -o /tmp/weighted-check
/tmp/weighted-check wall.txt diag.txt mixed.txt
~~~

The [verifier](../../scripts/weighted_flux/check.cpp) reads the [wall](../../scripts/weighted_flux/wall.txt), [diagonal](../../scripts/weighted_flux/diag.txt) and [mixed](../../scripts/weighted_flux/mixed.txt) coefficients. The words diagonal and mixed only distinguish the two interior coefficient tables. The successful output is

~~~
6909 wall boxes, 121 ramp intervals
wall.txt: 28694 triangle boxes, 36459 vertex tests, depth 24
diag.txt: 409989 triangle boxes, 492526 vertex tests, depth 38
mixed.txt: 310737 triangle boxes, 378719 vertex tests, depth 38
5774 angular rectangles
~~~

A search used floating point linear and quadratic optimization and local maximization. Reproduction uses only the three displayed input files and integer operations. Failure to certify either half of any split aborts the verification.

## 1. The functions

The header gives $H,N$, the number of trigonometric parts (sine alone or sine then cosine), a wall flag and $10^6\lambda$. The triangle bound to be checked is
$$
                \left|\sum_{\partial T}g\right|\le\lambda d_T+\beta b_T ,
$$
with $\beta=.012$ in the wall case and zero otherwise. The two interior functions used in the proof are divided by their respective $\lambda$ **after** this test. Write $s=\sqrt3$. Each part has frequencies
$$
        1,5,7,11,13,\ldots,6H-1,6H+1,\quad 3,9,\ldots,6H-3 .
$$
A row gives $10^{10}(a_f,c_{0f},\ldots,c_{N-1,f})$ and the radial factor for length $l$ is
$$
 H_f(l)=a_f[1+(2\cos(f\pi/6)-1)u]+u(1-u)\sum_{j=0}^{N-1}c_{jf}T_j(2l-3),
 \qquad u=(l-1)/(s-1).
$$
Here $T_j$ are Chebyshev polynomials of the first kind. The edge function is the sum of $H_f(l)\sin(f\theta)$ in the first part and $H_f(l)\cos(f\theta)$ in the second. Denote their unit coefficients by $s_f,c_f$ with missing parts zero. Multiples of three have zero unit coefficient. Thus $g(1,\theta)=A(\theta)\cos\theta+B(\theta)\sin\theta$ where
$$
\begin{split}
 A&=c_1+\sum_{j=1}^H(A_j\cos(6j\theta)+D_j\sin(6j\theta)),\\
 B&=s_1+\sum_{j=1}^H(B_j\cos(6j\theta)+E_j\sin(6j\theta)),\\
 A_j&=c_{6j-1}+c_{6j+1},\qquad D_j=s_{6j-1}+s_{6j+1},\\
 B_j&=s_{6j+1}-s_{6j-1},\qquad E_j=c_{6j-1}-c_{6j+1}.
\end{split}
$$
These are the two components of $V_g$. All frequencies are odd. The oriented sum vanishes on both a unit equilateral triangle and the shape $(1,1,s)$. For the first use $V_g$, and for the second use $H_f(s)=2\cos(f\pi/6)a_f$ and the directions at angles $\pm\pi/6$ to the long side.

For the wall table the routine `load` replaces the six unit coefficients at frequencies $1,5,7$ by the unique solution of
$$
 A(0)=A(\pi/6)=B(0)=B'(0)=0,\quad A'(0)=1/s,\quad B(\pi/6)=1-1/s .
$$
It then replaces the constant Chebyshev coefficient at sine frequency one to give $g_l(s,\pi/2)=-1/s$. All seven replacements are over $\mathbb Q(s)$. Thus at $l=1$ and angles $t=\pi/6,\pi/3,\pi/2$ the values of both $g(l,t)$ and $g(l,\pi-t)$ are respectively $(1-1/s)/2,0,1-1/s$. Their derivatives in $t$ at $\pi/3$ are $1/(2s)$. Also $g(s,\pi/2)=g(1,\pi/3)+g(1,2\pi/3)=0$.

## 2. Interval arithmetic and wall

The dyadic unit is $2^{-43}$. As in [WallFlux §7](../square/WallFlux.md), products use 128-bit intermediates, endpoints are rounded outwards, and the constants $\pi,s$ come from decimal lower bounds to 15 decimal places enlarged by two dyadic units after conversion. One can check the constants by Machin's formula with the alternating series through 14 terms and by squaring. Sine and cosine at the midpoint use Taylor polynomials of degrees 27 and 26 with one extra unit on each side ($3.2^{27}/27!<2^{-43}$). Complex powers at the midpoint are expanded by the frequency times the argument radius. The zero checks and interpolation tests keep assertions enabled. Floating point conversions are confined to failure or progress messages.

At the left wall take $l\in[1,2]$, $t\in[\pi/6,\pi/2]$, $x=l\cos t$, $y=l\sin t$. By [WallFlux (3)](../square/WallFlux.md) only $l\le 2\sin t$ is needed. For both reflected choices $g_\pm=g(l,t),g(l,\pi-t)$, the program checks
$$
               P=y/s+2xy/s-1+g_\pm\ge0.
$$
When $l\ge8/5$, replacing $x$ in $2xy/s$ by $\max(x,y/3)$ must give strictly more than $.012$. This proves the claims since the actual sum of depths is at least $x$. The strictly tested compact condition gives a uniform positive margin.

For $P$ near a zero, the anchor identities in §1 and the interval derivatives suffice. At $l=1$ first test $P_l>0$ and use either the inward positive angular derivative at an endpoint, or $P_t=0$ at $\pi/3$ and $P_{tt}>0$ on the box. At $(s,\pi/2)$ use $P_t<0$ and $P_l=0$ at the anchor with $P_{ll}>0$ on the box. The rectangle includes the whole path to the anchor. For $0\le x\le1$ the ramp comparison $B(\pi x/6)\le(1-1/s)x$ uses interval values and the derivative of the difference on intervals meeting an endpoint. It is strict away from the endpoints.

## 3. The triangle test

Use the shape cube from [WallFlux §7.3](../square/WallFlux.md),
$$
 A=\pi(1+u)/6,\quad B=A+\pi(1-u)v/4,\quad C=\pi-A-B,
 \quad D=(1-w)/\sin A+2w,\qquad 0\le u,v,w\le1 .
$$
In this section $A,B,C$ are ordered triangle angles, $D$ the circumdiameter, and $x,y,z$ their opposite sides. Write $H_f$ now for the complex radial factor, sine plus $i$ times cosine. The total is the imaginary part of the polynomial with terms
$$
 P_f e^{if\theta},\qquad
 P_f=H_f(x)-e^{\mp ifC}H_f(y)-e^{\pm ifB}H_f(z) .
$$
Both orientations are tested when the cosine part is present. For sine alone changing orientation just conjugates $P_f$ and one can reverse $\theta$ and the sign. A payment of $.012$ is allowed only if the entire box qualifies.

At each vertex take the sum of interval radii of real and imaginary parts as an error. Use midpoint coefficients for the rest. The grid begins with 64 angular intervals on $[0,\pi]$ (absolute values are $\pi$ periodic), with up to seven bisections. Sines and cosines use a 17-bit fractional table, checked within two units. The total cost of this approximation is two units times the sum of absolute component values. The dot products are bounded before multiplication. With $L_2$ the same absolute sum weighted by $f^2$, the interpolation error on an interval of length $\pi/n$ is bounded by $10L_2/(8n^2)$. A node is accepted when both endpoint magnitudes plus that error are at most the largest sampled magnitude so far plus a common tolerance. This largest magnitude can only increase. The tolerance, at least the finest grid error, is added in the returned upper bound.

Pure second derivatives in each of the three shape parameters are bounded by interval product rules. For each real radial part $H_f$ and phase $f\psi$ the bound in coordinate $i$ is
$$
 |H_f''|l_i^2+|H_f'||l_{ii}|+2f|H_f'||l_i\psi_i|+f^2|H_f|\psi_i^2 ,
$$
since $\psi=0,\mp C,\pm B$ is separately affine. Chebyshev values and the first two length derivatives are intersected with the bounds $1,2j^2,4j^2(j^2-1)/3$. For instance $T'_j=jU_{j-1}$, where $U_{j-1}(\cos x)=\sin(jx)/\sin x$ is a sum of $j$ complex exponentials of frequencies $j-1,j-3,\ldots,1-j$. Pairing opposite frequencies and differentiating the cosines as Chebyshev polynomials gives $|T_j''|\le j\sum_{r=0}^{j-1}(j-1-2r)^2=j^2(j^2-1)/3$ before the argument scaling. Add the second derivative bound for $\lambda d_T$ and multiply by the squared box width divided by eight, giving $e_u,e_v,e_w$. Multilinear interpolation requires this total allowance at every vertex for each sign and every fixed $\theta$.

The two lines of zero excess are treated exactly. Write $U,V,W$ for the relative position in a shape box.

* If $u=1,w=0$ touches the box, interpolate first in $v$. Its derivative bound of order two contains $(1-u)^2$, so at a given $U$ its error bound can be multiplied by $(1-U)^2$. Using also the one-dimensional factor $4U(1-U)$ or $4W(1-W)$ when interpolating the two other directions gives a total allowance of $(1-U)(4e_u+e_v)+4W e_w$.
* For a box starting at $u=v=0$ without payment, interpolate first in $w$. The only dependence on $w$ is through the affine $D$, with $0\le D_w=2-\csc A\le2u$ (differentiate in $u$). The program uses $2u_{\max}$ as the upper bound. Every term of the second derivative therefore admits the extra factor $U^2$ at a given $U$. A sufficient allowance is $U(4e_u+e_w)+4V e_v$.

These allowances are multilinear, hence can be charged at the vertices. On each omitted zero-cost vertex §1 gives the exact identity. The two special cases cannot overlap at the scales tested. Each shape coordinate is on a dyadic grid of denominator $2^{19}$. A cache stores exactly the three coordinates with the tested bound. A collision with a different key leads to recomputation.

## 4. Angular coverage

For a pair of orientations rotate the coordinates to give representatives $\pm r/2$ where $r=\pi x/6$, $0\le x\le1$. A further rotation of the edge function by $\phi=k\pi/12$ gives the vector difference divided by $x$
$$
 \sum_{j=1}^H \frac{2\sin(j\pi x/2)}x\, R_\phi
 \binom{D_j\cos(6j\phi)+A_j\sin(6j\phi)}
       {E_j\cos(6j\phi)+B_j\sin(6j\phi)} .
$$
Here $R_\phi$ is the standard rotation matrix. For $k=0,\ldots,11$ the internal sines and cosines are exact quadrant values. Use absolute projections on $(\cos\pi t,\sin\pi t)$ for $0\le t\le1$. Each rectangle in $(x,t)$ must have one witness among these 24 choices with lower bound **strictly above** $.598\lambda$. The certificate consequently covers every tangent and every pair, after division by $\lambda$.

The scalar factor is $j\pi\,\operatorname{sinc}(j\pi x/2)$ with $\operatorname{sinc}(y)=\int_0^1\cos(uy)\,du$. Its inner function has Lipschitz constant $1/2$. At the midpoint the program computes the sine of the multiple by complex multiplication and divides when its argument exceeds $1/10$. At smaller nonnegative arguments it uses the even polynomial through degree ten and one extra unit, since $(1/10)^{12}/13!<2^{-43}$. At $x=0$ this is precisely the derivative limit, including the factor $\pi/6$ from the parameter change. This finishes the finite verification.

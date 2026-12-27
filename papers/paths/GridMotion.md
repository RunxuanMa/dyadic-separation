# A jump-free interval below every primitive reference grid

Fix any primitive Pell orbit of [TwoAtoms §2](TwoAtoms.md), with positive $D=3k^2-M^2$ fixed, $\gcd(M,k)=1$, $M,k\to\infty$. Use
$$
 v=\frac{k}{\sqrt{M^2+k^2}},\qquad h_0=\frac{M}{\sqrt{M^2+k^2}},
 \quad \ell=Mv=kh_0,\quad N=2Mk,\quad B=v(2v-1)\asymp 1/N .
$$
Enlarge the square to side $\ell$. The even grid $X$ of sites $(iv,jh_0)$, $0\le i\le M$, $0\le j\le k$, $i+j$ even, has $n=(M+1)(k+1)/2$ points and spacing one.

**Theorem 1.** There are constants $C,c>0$ depending on the orbit such that for every sufficiently large term, **every** configuration of these $n$ points with actual enlarged spacing
$$
                     1-\varepsilon,\qquad
                  C/N^2\le\varepsilon\le c/N                     \tag{1}
$$
admits a velocity in the square strictly increasing all shortest distances. Consequently $F_n$ has no genuine jumps at any $(1-\varepsilon)/\ell$ in (1).

The lower and upper ends of the interval in $\varepsilon$ are of different orders. On the scale of the unit square this excludes drops from a sufficiently large constant times $k^{-5}$ below the reference spacing to a sufficiently small constant times $k^{-3}$ below it. Equivalently the deficit in capacity $\mathcal P(1/t)-\mathcal P(\ell)$ can grow from $O(1/N)$ to a fixed small positive constant. Here $\mathcal P(x)=2x^2/\sqrt3+(1+1/\sqrt3)x$. The argument does not apply to arbitrary smaller spacings.

## 1. Two estimates in the reflected grid

It suffices to treat arbitrary sequences with
$$
                  N^2\varepsilon\to\infty,\qquad
                  N\varepsilon\to0.                              \tag{2}
$$
Otherwise taking bounds $j/N^2,1/(jN)$ at increasingly late failures gives a counterexample to the sequential claim. In particular $\varepsilon=o(B)$.

Rescale once more by $1/(1-\varepsilon)$ for [SurfaceMatching](../square/SurfaceMatching.md). The side differs from $\ell$ by $o(1/k)$, so the nearest integers and bounded capacity gap are unchanged. After symmetry there is a complete matching to $X$, since the odd grid dimension allows the parity interchange. Work back at side $\ell$ and write $w_a$ for the actual displacement of site $a$ from the grid. We have
$$
     A=\max |w_a|=o(1),\qquad
     E=\sum_{\rm diagonals}|\Delta w|^2=o(1).
$$
The diagonals have index differences $(1,\pm1)$ up to sign. Let $W$ denote the sum of the absolute inward normal displacements at wall sites, with both components included at corners. For a diagonal with original vector $e$, $e\cdot\Delta w\ge-\varepsilon-|\Delta w|^2/2$. Adding the linear terms produces just the negative wall terms with positive coefficients bounded away from zero, by internal cancellation. Hence
$$
        W+\sum_{\rm diagonals}|e\cdot\Delta w|
               \le C_1(E+N\varepsilon),\qquad E\le C_1 A .        \tag{3}
$$

For the second estimate, the sum of the absolute changes of squared lengths on the diagonal edges is bounded by the first estimate. The sum on horizontal edges is $O(1)$ as well. One way to see the latter assertion is to use SurfaceMatching §4 on the rescaled square, where the sum of all short lengths in excess of one is bounded. Its matched triangles are the elementary ones of the grid by uniform closeness. Returning to side $\ell$ costs $O(N\varepsilon)$ and replacing the horizontal reference length one by $2v$ costs $O(NB)$. Alternatively the row telescoping estimate of [ResidualModes §3](../square/ResidualModes.md) works with $E+N\varepsilon$ in place of $E$ in the first variation bound. Each change of squared length is $O(A)$. Their sum of squares is therefore $O(A)$. Apply the triangle and rotation estimates of ResidualModes §§1–2, with squared-length changes measured from the reference on each edge. The aligning symmetry must be the identity by the $o(1)$ displacement, since two independent directions converge uniformly to their reference directions. This proves (3).

Restore all wall normals to zero and extend the displacements by vector reflection, calling them $(U,V)$ on the reflected torus. Use the common index $i\bmod N$ of TwoAtoms, for which the steps along the positive diagonal, the negative diagonal and the horizontal are $1,T,Z$ respectively. Thus
$$
 T^2\equiv1,\quad Z=T+1,\quad TZ\equiv Z\bmod N,\qquad
                      T/N=z+O(N^{-2})
$$
for a fixed quadratic irrational $z\in(0,1)$. Set
$$
 \begin{gathered}
  p_i=vU_i+h_0V_i,\qquad p_{Ti}=vU_i-h_0V_i,\qquad
  b_i=p_{i+1}-p_i,\qquad d_i=p_{i+T}-p_i,\\
  J_0=(1/(2v),1/(2h_0)),\qquad \bar J_0=(1/(2v),-1/(2h_0)).
 \end{gathered}
$$
In this note $p$ is unscaled. It is odd. The restored positive diagonal vector is
$$
                    (v,h_0)+J_0 b_i+\bar J_0 d_{Ti}.
$$
It represents an actual diagonal, possibly after reflection. Each restored component is at least the corresponding positive actual component. Thus for $M_1=A+N\varepsilon=o(1)$,
$$
 \sum |b_i|=O(M_1),\qquad \sum d_i^2=O(A),\qquad
                     b_i\ge-C_2(\varepsilon+d_{Ti}^2).            \tag{4}
$$
The first two bounds use (3), bounded multiplicities and $\sum_{\rm walls}|w_{\rm normal}|^2\le AW$. For the third, square the restored length and absorb $O(b_i^2)$ in the negative part when $b_i<0$. Also
$$
                  A\le C_2(\max |p_i|+\varepsilon).              \tag{5}
$$
In fact the restored vectors are controlled by $\max |p_i|$. At an incident diagonal the restoration increases the length by at least a constant times each restored normal, since both oriented components stay bounded below. Each normal is therefore $O(\max |p_i|+\varepsilon)$.

### A forward estimate

The circular variation of the sampled array $d_i^2$ in its ordinary index is $O(AM_1)$ by (4) and $\max|d_i|=O(A)$. For $1\le l\le N$ the points $T(i+j)/N$ with $0\le j<l$ have spacing $\gg1/l$ modulo one. This follows from bad approximability of $z$ and the $O(N^{-2})$ error for $l\le c_3 N$ with $c_3$ small, then the permutation property for larger $l$. Averaging over disjoint intervals of length comparable to $1/l$ and adding the variation bounds the sum of samples by $O(lA/N+AM_1)$. Hence for every $i$,
$$
        p_{i+l}\ge p_i-C_4(l\varepsilon+lA/N+AM_1).               \tag{6}
$$

### A wall segment

We claim
$$
                         A=O(\sqrt{\varepsilon}).                \tag{7}
$$
Take $r=\lfloor N\sqrt{\varepsilon}\rfloor\to\infty$, so $r=o(k)$. From a maximum of $p$ advance by at most $4k$ positive diagonal steps to a bottom wall index $i$ (multiple of $2k$) from which $r$ consecutive forward horizontal steps can be taken without crossing a vertical wall. Indeed the next two such bottom indices differ horizontally by $2k\bmod 2M$, a distance $\gg k$ even modulo $M$, so one has room. Formula (6) gives a loss $O(k\varepsilon)+o(A)$.

At each point of this bottom segment $p=vU$. The actual horizontal length is at least $1-\varepsilon$, and its vertical component is just a difference of wall retreats. Restoring the horizontal normals can only increase the horizontal component. Summing the horizontal projections gives for $0\le j\le r$
$$
                 p_{i+jZ}\ge p_i-C_5 r(B+\varepsilon)-O(AW).
$$
Here the sum of the squares of the vertical differences is $O(AW)$. In particular even a concentration of the retreats does not cost $r A^2$.

The phases of this segment have largest gap $O(1/r)$. Use a convergent denominator comparable to $r$ for $z$, and $Z/N=z+O(1/N)$ with $r^2=o(N)$. Some index thus needs at most $O(N/r)$ further positive diagonal steps to a minimum of $p$. Apply (6) again. Since $p$ is odd, (5) now yields
$$
 A\le C_6\big(k\varepsilon+rB+N\varepsilon/r+\varepsilon\big)+o(A).
$$
All terms in parentheses are $O(\sqrt\varepsilon)$, proving (7). In particular $M_1=O(N\varepsilon)$, since $N\sqrt{\varepsilon}\to\infty$.

## 2. A correction for the transverse squares

Motion directly towards $X$ would have to control the square of the transverse change at **each** active diagonal. Estimate (7) alone gives only $O(\varepsilon)$ there. We construct an odd periodic correction $u$ with
$$
 \begin{aligned}
    u_{i+1}-u_i &\ge d_{Ti}^2-o(\varepsilon),&
               |u_{i+1}-u_i|&=O(\varepsilon),\\
    |u_{i+T}-u_i|&=o(\varepsilon),&
               |u_{i+Z}-u_i|&=O(\varepsilon)                     \tag{8}
 \end{aligned}
$$
uniformly. This uses both the bounded variation estimate and the congruence $T^2\equiv1$.

Choose a convergent denominator $b$ for $z$ with $b\asymp k$, possible by bounded partial quotients. Put
$$
 G_l=\max_{|j|\le b}d_{l+j}^2,\qquad \bar G=N^{-1}\sum_l G_l .
$$
The variation of $G$ is no larger than that of $d^2$. Indeed at every height the superlevel set is the union of the corresponding discrete intervals enlarged by $b$ at each end. This cannot increase the number of boundary edges. Integrate over heights to get the variation claim. Also the difference from $d_l^2$ is bounded by the variation within that neighborhood. Thus
$$
 \max G_l=O(\varepsilon),\qquad
 \operatorname{Var}G=O(AM_1),\qquad
       \sum G_l=O(A+b AM_1)=o(N\varepsilon).                      \tag{9}
$$
For the last equality use $A/(N\varepsilon)=O(1/(N\sqrt\varepsilon))$ and $bA=O(k\sqrt\varepsilon)=o(1)$.

Define
$$
 u_0=0,\qquad u_{i+1}-u_i=
   \frac{1}{2b}\sum_{\pm}\sum_{j=0}^{b-1}G_{Ti\pm j}-\bar G .
$$
The increments have sum zero, and are invariant under $i\mapsto-1-i$ because $d_{-T-l}=d_l$. This gives an odd periodic $u$. Each term in the average is at least $d_{Ti}^2$, giving the first line of (8).

To estimate the $T$ step form the array
$$
             H_i=\sum_{l=0}^{T-1} G_{T(i+l)}-T\bar G.
$$
It has mean zero and
$$
             H_{i+1}-H_i=G_{Ti+1}-G_{Ti},\qquad
                      \operatorname{Var}H=\operatorname{Var}G .
$$
The $T$ step of $u$ is the average of $H_{i\pm jT}$ over the two signs and $0\le j<b$, again by $T^2\equiv1$. Each set of $b$ sample phases differs from a translated equally spaced grid by $O(1/b)$ per point, by the convergent property and $T/N=z+O(N^{-2})$. Thus the error of the sample average from the full mean is $O(\operatorname{Var}H/b)$ by summation by parts, or by integrating the interval discrepancies. This is $O(\sqrt{\varepsilon}N\varepsilon/k)=o(\varepsilon)$. Since $Z=T+1$, this proves (8).

## 3. A simultaneous improving velocity

Let $R_a$ be the vector restoring the wall normals at site $a$, zero elsewhere. The correction field $L_a=J_0 u_i+\bar J_0 u_{Ti}$ at its index respects the same vector reflections as the displacement. Thus it has zero normal on each corresponding wall. Use the velocity
$$
                       -w_a+R_a+C_7 L_a                         \tag{10}
$$
with a sufficiently large fixed constant $C_7>0$. This is permitted by the square, since all sites whose reference coordinates are off a given wall have a fixed margin from that wall. Actual points on a wall have zero normal velocity there.

For an active diagonal choose its oriented reflected representation with reference $e=(v,h_0)$ and actual vector $e'=e+\Delta w$. Write $\nu$ for the sum of absolute normal retreats of its endpoints. The oriented components of $\Delta R$ are nonnegative, with sum $\nu$, and
$$
 e'\cdot \Delta R\ge c_8\nu,\qquad
           e'+\Delta R=e+J_0 b_i+\bar J_0 d_{Ti}.
$$
Since $|e'|=1-\varepsilon$, expansion of the last identity gives $|b_i|\le C(\varepsilon+d_{Ti}^2+\nu)$, absorbing a term $O(b_i^2)$. It follows that
$$
 \begin{aligned}
 e'\cdot(-\Delta w+\Delta R)
 &=\frac{1-(1-\varepsilon)^2-|\Delta w|^2}{2}+e'\cdot\Delta R\\
 &\ge \varepsilon-C_9 d_{Ti}^2-o(\varepsilon).
 \end{aligned}
$$
Indeed $O(\nu^2)$ is absorbed by $c_8\nu$ as $\nu=o(1)$. By (8), $e\cdot J_0=1$, $e\cdot\bar J_0=0$ and $e'=e+o(1)$,
$$
                    e'\cdot\Delta L\ge d_{Ti}^2-o(\varepsilon).
$$
Take $C_7>C_9$. The squared-length derivative is positive at every such diagonal.

On an active horizontal edge the first term of (10) gives a product with the actual edge at least
$$
          \tfrac12\big(4v^2-(1-\varepsilon)^2-O(A^2)\big)\gg B
$$
since $A^2=O(\varepsilon)=o(B)$. The restoration has a nonnegative product in the horizontal component and costs at worst $O(A^2)$ in the vertical component. The $L$ term costs $O(\varepsilon)$ by (8) and $TZ\equiv Z$. Thus all these edges lengthen too. Other types of pairs have a fixed slack by the uniform closeness to $X$. This proves strict increase for a short straight motion, with no uniform lower bound on its duration required.

If the optimal score at a requested spacing in (1) is already attained by a configuration with larger actual spacing, it is also attained to the immediate right. Otherwise (10) increases the actual spacing with arbitrarily small score change, by continuity. In both cases $F_n(t)=F_n(t+)$. This proves Theorem 1. $\square$

For the still narrower range where $N^2\varepsilon$ stays bounded see [RegularLevels](RegularLevels.md). The proof here is independent of the sharp window inequality there.

# Which parts of the limiting profile exclude actual jumps?

We give a necessary condition on the location of **finite** jumps and count the primitive orbits that survive the condition. The result concerns all competing packings of a specified population. The interval where it applies is near the maximum-density grid. It does not assert that any large population is jump-free over its entire feasible interval.

## 1. The exclusion theorem

Use any fixed primitive Pell orbit with $D>0$, the notation of [TwoAtoms §2](TwoAtoms.md) and the successive lower fractions of [WindowOrder §1](WindowOrder.md). The unit-square spacing and the rescaled score are
$$
      t(m)=\frac{1+mB/N}{\ell},\qquad
                   f_j(m)=F_n(t(m))-S(X),
$$
where $j$ is the exponent of $2+\sqrt3$. Reserve $B=v(2v-1)$ for the square in this note, and write $K_0=1/(Hz-P)$, $K_1=1/\delta$ for the two inverse window lengths in a step of WindowOrder. Use
$$
     r_0=H K_0,\quad r_1=h K_1,\quad
     m_i=\theta(K_i-1)-r_i,\quad w=\theta L,
             \qquad \theta=D/(4\sqrt3).
$$
Let $m_*$ be the maximum of the limiting parameter. The values $N(\ell T_n-1)/B$ tend to $m_*$ by [PhaseFrontier §7](PhaseFrontier.md). Use the finite set
$$
  \mathcal C=\{\,m_1:\ w<1,\quad 2\theta(1-\delta)>h\,\} .          \tag{1}
$$
These are decreasing-step endpoints, with $h<2\theta$. None has $m_1=0$ by irrationality and the formula for $z$.

**Theorem 1.**

1. On every compact interval contained in $(-\infty,m_*)\setminus\mathcal C$, all the functions $f_j$ for sufficiently large $j$ are Lipschitz with a common constant. In particular there are no genuine jumps there.
2. For some $c>0$ the following holds. Take any sequence of genuine jumps on terms with $j\to\infty$ and enlarged spacings $\ell t\ge 1-c/N$. Their $m$ parameters stay bounded, and all limit points belong to $\mathcal C$ or to $\{m_*\}$ if $m_*>0$. If $m_*=0$, then $\ell T_n=1$ eventually and zero is excluded as a possible limit of the jump parameters.
3. For example, on each primitive orbit with **no negative element** of $\mathcal C$, no jumps occur anywhere in
$$
                   (0,T_n)\cap[(1-c/N)/\ell,\,1/\ell]            \tag{2}
$$
for all sufficiently large terms. An actual jump tending to a negative $m_1$ is already known on the two orbits of [TwoAtoms](TwoAtoms.md). Section 4 gives the proportions of the necessary conditions over all primitive orbits.

Part 2 uses a separate motion estimate, [GridMotion](GridMotion.md), below the scale of bounded $m$. The proof of Part 1 uses the **equality cases** for optimal sliding-window variance. Uniform convergence of $f_j$ to a continuous graph would leave open arbitrarily small jumps.

## 2. A feasible direction at regular parameters

Use $V_\rho=1+d_\rho$, with $d_\rho(x)=\rho((x,x+z])-rz$ for mass $r$. Write $\mathcal H(r)$ for the maximum variance in [WindowOrder (5)](WindowOrder.md). Take a sequence of requested parameters approaching an interior level $m\notin\mathcal C$. Every jump of the limiting profile belongs to (1). Indeed $2w>1$ would imply $2\theta(1-\delta)>h$ since $h L=1-q\delta\le1-\delta$. Hence $R$ is continuous here.

Take **any** global optimizers on the sequence. By the signed global reduction of TwoAtoms §2 and convergence of the scores to $c_D P_* R(m)$, each subsequential limiting measure $\rho$ has
$$
           r=R(m)>0,\qquad \int d_\rho^2=\mathcal H(r),\qquad
                        \theta\mathcal H(r)-r=m.                  \tag{3}
$$
In fact the score upper bound forces equality of the limiting mass with $R(m)$ because $c_D P_*>0$. Formula (10) in WindowOrder and the endpoint rule there force equality of the parameters as well. This works with the actual spacings of optimizers even when they exceed the requested spacings.

We need a positive measure, allowing zero, $\zeta$ of mass $r'<r$, even, with a **strict** margin $d_\zeta\ge-1+\eta$ and
$$
         1+\frac{2\theta}{r-r'}
               \left(\int d_\rho d_\zeta-\mathcal H(r)\right)>0 . \tag{4}
$$
It may be taken to have a continuous density.

If $m_1<m<m_0$ on a decreasing step, express $r=r_0+\tau(r_1-r_0)$ with $0<\tau<1$. The equality case of WindowOrder gives $\rho=(1-\tau)\rho_0+\tau\rho_1$ with even endpoint measures and nested binary windows. Initially use $\zeta=\rho_0$. Then $\int d_\rho d_\zeta=K_0-1$ and the left side of (4) is $1-2w\tau>0$ by the strictly decreasing root in (10) there. Convolve with a smooth even approximate identity and mix in a small proportion of the uniform measure at the same mass. This gives the desired margin and preserves (4) by $L^2$ convergence. If $r_0=0$ use zero directly.

If $m$ equals a decreasing-step endpoint $m_1$ outside (1), take $\zeta=0$. This works since $r=h K_1$ and $2\theta(1-\delta)<h$. Equality would give $D+Dp+ha=3\sqrt3 h$ in the notation $z=(\sqrt3-a)/D$, which is impossible. These cases exhaust all interior parameters outside (1).

### 2.1 Lifting the direction to the square

Here we detail the changes to [LowPeak §3](LowPeak.md). Work in the enlarged square and use its notation, replacing the vertical step there by $h_0$ to distinguish it from the order. Thus $J_0=(1/(2v),1/(2h_0))$, $\bar J_0=(1/(2v),-1/(2h_0))$, and after wall restoration the displacement is $B(J_0p_i+\bar J_0 p_{Ti})$. Use $b_i=p_{i+1}-p_i$, $d_l^a=p_{l+a}-p_l$ for $a=T,Z$, actual spacing $\sigma$, and
$$
 E_i=(v,h_0)+B(J_0b_i+\bar J_0d_{Ti}^T),\quad
 \alpha_i=\frac{|E_i|^2-\sigma^2}{2B}\ge0,\qquad
 \theta_k=NB|J_0|^2/2 .
$$
As in LowPeak (7)–(8), $\sum|b_i|=O(1)$, $\alpha_{-1-i}=\alpha_i$, $\sum\alpha_i\to r$, the grid measures of $\alpha$ tend weakly to $\rho$, and with $W_l^a$ denoting consecutive sums from $l$ of length $a$,
$$
  W_l^a(\alpha)=d_l^a+rz+o(1),\qquad |b_i|\le\alpha_i+O(1/N).
$$
The estimates are uniform in indices. They follow by expanding the displayed squared length and averaging the bounded-variation square term along the $T$ rotation. This uses the bounded signed parameter of (3) and the displacement and variation bounds in TwoAtoms §2. In particular $d^T$ converges in $L^2$ to $d_\rho$.

Discretize $\zeta$ on the cells $[i/N,(i+1)/N)$ with weights $\zeta_i$. They have the mass reflection symmetry. Put
$$
 \begin{aligned}
 \lambda_k&=(\textstyle\sum_i\alpha_i-r')^{-1},&
 a_i'&=\lambda_k(\alpha_i-\zeta_i),\\
 q_l&=T/N-W_l^T(a'),&
 L_l&=2\theta_k d_l^T q_l,\qquad \bar L=N^{-1}\sum_l L_l,\\
 \dot b_i&=1/N-a_i'+(\bar L-L_{Ti})/N,&
 \dot p_0&=0,\qquad \dot p_{i+1}-\dot p_i=\dot b_i.
 \end{aligned}                                                    \tag{5}
$$
Since $\sum a_i'=1$, the increments have zero sum. They have mass reflection symmetry by $T^2\equiv1$, so $\dot p$ is odd. The sum of their absolute values is bounded. The arrays $L_l$ have bounded supremum and variation, so equidistribution of the $T$ rotation on segments, as in LowPeak (11), gives uniformly for $a=T,Z$
$$
    \dot d_l^a=a/N-W_l^a(a')+o(1)
       =\lambda_k\big(d_\zeta(l/N)-d_l^a\big)+o(1).
$$
The continuous density guarantees the uniform approximation for the inserted weights. In particular $1+\bar L$ tends to the left side of (4).

Give sites velocity $B(J_0\dot p_i+\bar J_0\dot p_{Ti})$ and add a fixed large multiple $C$ of the wall normal restoration, as in LowPeak. For the restored diagonal the product with its induced velocity divided by $B$ is at least
$$
                (1+\bar L)/N-O(\alpha_i)-o(1/N)
$$
by LowPeak (13), using only $a_i'\le\lambda_k\alpha_i$. On an actual active diagonal $\alpha_i$ is comparable to the sum of the normal retreats divided by $B$, with equivalence also at zero. Restoring the normals in the velocity therefore absorbs the negative multiple for large fixed $C$. The length derivative is $\gg B/N$.

For an actual active horizontal edge with total horizontal retreat $B\nu$,
$$
           d_i^Z+d_{Ti}^Z=-2+2v\nu+O(1/N),\qquad
      \dot d_i^Z+\dot d_{Ti}^Z\ge2\lambda_k(\eta-v\nu)+o(1).
$$
The second bound uses the strict margin in (4). Thus the horizontal velocity difference divided by $B$ is at least $\lambda_k\eta/v+(C-\lambda_k)\nu+o(1)$. The vertical product before division is $O_C(B^2)$. This proves a strictly positive length derivative $\gg B$. The velocity is permitted at every wall, including corners, and all other types of edges have fixed slack.

The score derivative in the unit square is $O(1)$ by the summation by parts of LowPeak §3.3. More explicitly, the grid primitive is $O(k)$ by [FourOrbits §2](FourOrbits.md) and the extension there to both parities applies verbatim to each fixed seed. Replacing the vector coefficient by that of $J_0$ changes it by $O(NB)=O(1)$. Thus the grid derivative is bounded by $O(nBk/\ell)\sum|\dot b_i|$ plus $O_C(nB/\ell)$ for the wall normals. Moving the evaluation point from the grid costs $O_C(n^2 B^2/\ell^2)$ by summing the reciprocal distances. This proves a bounded score cost per unit increase of the scaled parameter.

On a compact parameter interval as in Part 1 the motion bounds can be made uniform over all maximizing configurations for sufficiently large $j$. Otherwise a violating sequence with best constants deteriorating without bound has a convergent subsequence as in (3), on which (4)–(5) give fixed bounds. If the actual spacing is already larger, the optimizer remains feasible immediately to the right. In the equality case the velocity gives right continuity and a uniform lower bound for the lower right difference quotient of $f_j$. Left continuity follows by compactness. Each $f_j$ is semialgebraic by Paper II and has finitely many analytic pieces. Applying the derivative bound to each piece and adding proves Part 1.

## 3. The scale outside compact intervals

By [GridMotion](GridMotion.md), a genuine jump with $\ell t\ge1-c/N$ has $1-\ell t<C/N^2$ for suitable fixed constants. Since $B\asymp1/N$ its parameter is bounded below. The upper bound follows from the packing limit, and Part 1 excludes all interior limits outside (1).

For completeness, if $m_*=0$ the endpoint itself requires an argument. In this case the only measure attaining the maximum parameter has mass zero by WindowOrder §3. Hence for any actual spacings with parameters tending to zero the maximal matching displacement $A$ satisfies $A=o(B)$. Indeed the restored normalized increments above have sum of absolute values tending to zero since $\sum\alpha_i\to0$ and the expansion
$$
          \alpha_i=b_i+[\theta_k(d_{Ti}^T)^2-m_{\rm actual}]/N
                       +O(|b_i|/N+1/N^2)
$$
has $d^T\to0$ in $L^2$. Use oddness for the restored $p$, and the bound on the actual normal retreats from the adjacent diagonals as in GridMotion (5).

Write $e=(1-\sigma)_+$. In the notation of GridMotion, the first part of (3) gives now
$$
                A\le C_1(Ne+N A^2).
$$
Indeed $E=O(NA^2)$ by the maximum displacement, and the restored projection differences have absolute sum $O(E+Ne)$, controlling the displacement by oddness and the single orbit. In particular $\sigma\ge1$ forces $A=0$ for large terms since $NA=o(1)$. This proves the packing endpoint assertion by considering actual packing maxima. For $\sigma<1$ one has $A=O(Ne)$ and $A^2=o(e)$. Motion directly back to $X$ therefore strictly increases all active lengths. The product of the current edge and its velocity is at least $(1-\sigma^2-4A^2)/2>0$. This excludes a sequence of jumps tending to zero in parameter. Part 3 now follows since $m_*>0$ is outside (2), and $0\notin\mathcal C$.

## 4. Counting the necessary locations

Write $s=\sqrt3$. The set (1) includes all the limiting drops in [AllLevels Theorem 2](AllLevels.md), including the finite exceptional list. The **additional** members have a simple description. Use a representative $(b,h)$ in the orbit, with
$$
        h\ge2,\qquad b>h,\qquad E=sh-b,\qquad
              E<3-s,\quad D>2sh+E,\qquad D=3h^2-b^2 .            \tag{6}
$$
Here $E>0$ automatically. Use the order $h$ of this representative. These levels all have negative parameter. The two ordinary rules combined require $1<E<6-2s$ since $D=2shE-E^2$ and (6) forces $E>1$. There is at most one such representative, by the ratio $2+s$ between successive values of $E$. In particular if $D>47$, **at most one** interior parameter can be an accumulation point of jumps in Part 2, apart from the possible positive packing endpoint.

Here is a verification. A possible extra order satisfies
$$
                     2\theta L<1,\qquad D(1-\delta)>2sh .
$$
The case $h=1$ is excluded by $1-\delta=L$. For $h\ge2$ let $z=(s-a)/D$, and write as in AllLevels §2
$$
 b=Dp+ha,\qquad v_*=Dc+qa,\qquad E=sh-b,\quad e_*=v_*-sq=DL .
$$
In this notation $0<e_*<2s$, $D>2sh+E$. The lattice identities used there yield
$$
 d_*=(v_*^2-3q^2)/D\ge2,\quad C_*=(v_*b-3qh)/D\le1,\quad
 d_*h=C_*q+v_*,\quad d_*b=C_*v_*+3q,\quad d_*\mid C_*^2-3 .
$$
All these quantities $d_*,C_*$ are integral. Now
$$
        d_*<\frac{12(q+1)}{2s h}\le 2s,\qquad
                      q(d_*-C_*-s)<e_*<2s.
$$
Thus $d_*=2,3$ and $C_*\ge-3$. Except at $(d_*,C_*)=(2,1)$ the second inequality gives $q<2s/(2-s)<13$. The finite test is empty. For $1\le q\le12$ and $sq<v_*<s(q+2)$ enumerate $d_*=2,3$, $C_*=-3,\ldots,1$ with the indicated divisibility, skipping $(2,1)$. Retain integral $D,h,b$ from the displayed identities and require $h>q$, $sh>b$, $D+b>3sh$. No tuple passes. [regular_levels.py](../../scripts/peak_paths/regular_levels.py) verifies this with integers.

At $(2,1)$ one has $q=b-h$, $v_*=3h-b$, $e_*=(1+s)E$, and $(b,h)$ represents the orbit as in AllLevels. This proves necessity of (6). Conversely given (6), the same integers give $0<q<h$ and $p=(b-ha)/D$, $c=(v_*-qa)/D$ integral, $hc-qp=1$, $hz-p=E/D\in(0,1)$ and $L=(1+s)E/D>0$. They define a step in WindowOrder. To see this last point, the determinant and the opposite sides of $z$ characterize neighbors in the mediant search. Starting with the two fractions $0/1,1/1$, replace one at a time by the mediant, keeping the bracket containing $z$. A pair of nonnegative neighbors bracketing $z$ with unequal denominators has a unique preceding pair obtained by subtracting the smaller denominator and its numerator from the larger. The new fraction is still on the same side of $z$, with numerator between zero and its denominator, by the determinant one identity. This goes back to $0/1,1/1$. Here $p/h<c/q\le1$ since $p<h$, $q<h$ and $hc=qp+1$. The last move creating $(h,p)$ was a lower move, precisely a recorded step of WindowOrder, whose updates merely batch the intervening upper moves. Formula (6) now implies the extra test and $D<4sh+E$, hence $m_1<0$.

**Theorem 2.** Count primitive orbits with $0<D\le Y$ as in AllLevels, and let $Y\to\infty$. The proportions with the following necessary candidates have the indicated limits.
$$
\begin{array}{l|c}
 \text{interior candidates in (1)} &\text{proportion}\\\hline
 \text{at least one}&\log(6-2s)/\log(2+s)=.706589\ldots\\
 \text{a positive one}&\log(3-s)/\log(2+s)=.180264\ldots\\
 \text{a negative one}&\log 2/\log(2+s)=.526324\ldots\\
 \text{one at which the limiting profile is continuous}
                &\log(3-s)/\log(2+s)=.180264\ldots
\end{array}                                                       \tag{7}
$$
In particular the proportion of orbits for which Part 3 guarantees absence of **all** jumps in (2) tends to $1-\log2/\log(2+s)$. The interval constant and the first index may depend on the orbit.

**Proof.** For the ordinary and extra candidates the limiting strip in $(h,E)$ has $1<E<6-2s$. The distinction between $D>2sh+E$ and $E>1$ changes no proportion since the boundary tends to $E=1$ as $h\to\infty$. Similarly the sign changes at a boundary tending to $E=2$. The limiting drops have $E>3-s$. Thus for the four rows of (7) the relevant open intervals in order are
$$
        (1,6-2s),\quad(2,6-2s),\quad(1,2),\quad(1,3-s).
$$
Each has upper to lower ratio below $2+s$, so it counts no representative twice. The proof of [AllLevels Theorem 3](AllLevels.md) works unchanged on these bounded strips bounded away from zero. The proportion is the logarithm of that ratio divided by $\log(2+s)$. The finite exceptions do not affect the result. $\square$

Thus even at the scale described by a limiting distribution, the distinction between regular values, continuous joins, limiting drops and the packing endpoint matters. The positive occurrences proved in [FourOrbits](FourOrbits.md) and the exclusions above leave open both the natural density of the populations with a jump and the existence of infinitely many $n$ with no jump at any spacing.

# Zero box dimension of the physical minimum set

We sharpen the power saving in [PorousMinima](PorousMinima.md) to a subpower count. The reason is a constraint on branching at **several** scales. On a small interval the physical section, after rescaling, is a common periodic function plus a polynomial to high accuracy. Four separated points near the minimum determine its cubic coefficient to much higher accuracy than their individual positions. This coefficient records the address of the interval in reverse order.

## 1. Results

Keep $\Phi,m_*,\alpha=1/\sqrt3$ and the charts $f(u)$, $u=x-\alpha y\bmod 1$ of PorousMinima. We will use
$$
                  d=2-\sqrt3,\qquad \lambda=1/d .
$$

**Theorem 1.** For $0<r<1/2$ the set
$$
                  \{(x,y):\Phi(x,y)\le m_*+r^2\}
$$
can be covered by at most $\exp(C\sqrt{\log(1/r)})$ squares of side $r$ for an absolute constant $C$. In particular the minimum set has upper box dimension **zero**. The same estimate with a changed constant holds with any fixed positive multiplier of $r^2$.

**Corollary 2.** At any fixed primitive even ordinary seed, for bounded loss in the units of DigitPrices, the possible median indices are contained in
$$
                       \exp(O(\sqrt{\log k}))
$$
bands of width $O(\sqrt k)$ and with gaps at least $c k$. The number with conjugate in an arbitrary interval of length $w$ is at most
$$
             (1+w\sqrt k)\exp(O(\sqrt{\log k})).                  \tag{1}
$$
In particular the number of **joint** choices of physical bands for all the columns together is $k^{o(1)}$, even when their choices are independent. When each conjugate angle is constrained to an interval of length $O(\sqrt{\log k/k})$, the number of actual joint index choices is also $k^{o(1)}$.

Indeed, use [PhysicalBands (1)](PhysicalBands.md) with $r=\sqrt{\log k/k}$. Apply Theorem 1 in place of the previous power saving in the proof of PhysicalBands §4. The additional factors polynomial in $\log k$ are absorbed. The joint assertion uses that the seed, hence the number of columns, is fixed. Bounded adjustments and fixed translations in the angle restrictions are allowed.

## 2. Extracting a common function

Define $B(t)=t(t-1)(t-1/2)$ on $[0,1]$, extended periodically. For $\rho=\alpha$ or $d$ let $H_\rho$ be the continuous mean-zero solution of
$$
                   H_\rho(u+\rho)-H_\rho(u)=B(u).                 \tag{2}
$$
This exists and is unique. Indeed $\int B=0$ and $B'''=6\,du-6\delta_0$, and the nonzero Fourier coefficients are obtained by division by $\exp(2\pi i n\rho)-1$. Absolute convergence follows from bad approximability and the $O(|n|^{-3})$ coefficients of $B$. Uniqueness follows by irrationality.

We claim that on finitely many chart pieces, after a fixed affine change of transverse coordinate and division by a fixed **positive** number, $f-m_*$ has the form
$$
                   H_d(t)+P(t),\qquad  P\in C^{2,1/2},           \tag{3}
$$
where $0\le t\le1$ and the domain on each piece is a closed subinterval. Constants for $P$ may depend on the pieces.

To see this use (3)–(6) of PorousMinima with the symbols $A,I,g,\lambda_0$ there. In particular
$$
        A(u+\alpha)-A(u)=I(u),\qquad
           I'''=g\,du-\lambda_0(\delta_0+\delta_{-\alpha}).
$$
We have
$$
     A(u)=\tfrac{\lambda_0}{6}
                (H_\alpha(u)+H_\alpha(u+\alpha)) + R(u),
                     \qquad R\in C^{2,1/2}.                       \tag{4}
$$
For this regularity, first $|\widehat g(n)|=O(\log(2+|n|)/|n|)$ for $n\ne0$. In fact away from $0,-\alpha$ the density of PorousMinima (4) satisfies
$$
            |g'(u)|\le C/\operatorname{dist}(u,\{0,-\alpha\}).
$$
Differentiate the split integrals for $g$ in the proof there. The third $x$ derivatives of corner distance terms in $K$ have magnitude bounded by $C$ times inverse squared distance, whose integral along a line is bounded by $C$ times inverse perpendicular distance. The moving endpoints contribute second derivatives at the vertical side, bounded by inverse distance to the nearest corner there, and one-sided derivatives of the side polynomial or smooth terms. The side functions of $t$ from the corner distances themselves are linear or smooth up to each end. This gives the bound. Remove arcs of radius $1/|n|$ about the two singular phases, using the logarithmic bound of PorousMinima on them, and integrate by parts on the remainder to obtain the Fourier estimate.

By subtracting (2) and its translate, the third derivative of the rotation difference of $R$ is $(g-2\lambda_0)\,du$. On a dyadic block $L\le|n|<2L$, $L\ge2$, one has
$$
        \sum |n|^{5/2}|\widehat R(n)|
             \le C L^{-3/2}\log L\sum \|n\alpha\|^{-1}
             \le C' L^{-1/2}(\log L)^2 .
$$
The sums are over the block, $\|\,\|$ denotes circle distance to zero, and the last bound uses separation by $c/L$ and the same distance from zero. The dyadic bounds are summable, giving (4) by absolute convergence and the $1/2$-Hölder bound on the second derivative. By (2) we can replace the translated $H_\alpha$ by $H_\alpha+B$. Split the charts at $u=0$. On each closed side the other terms in $f$ from PorousMinima §4 have second derivative Hölder of order $1/2$ up to the endpoint, by their integrable logarithmic third derivative bound. We have reduced the common term to $(\lambda_0/3)H_\alpha$ with a positive coefficient.

## 3. Exact rescaling

Both $\rho=\alpha,d$ satisfy $1/\rho=b-d$, with $b=2,4$ respectively. There are quartics $Q_\rho(t)$, with their constant terms chosen appropriately, for which
$$
                  H_\rho(\rho t)=\rho^2 H_d(t)+Q_\rho(t)
                                     \qquad(0\le t\le1).          \tag{5}
$$
Writing $s=\sqrt3$, the coefficients from degree four to degree one are
$$
\begin{array}{c|rrrr}
 \alpha&s/36&1/6-s/18&-1/4+s/9&1/12-s/12\\
 d&d^3/4&-19/2+11s/2&7/4-s&5/4-3s/4 .
\end{array}                                                       \tag{6}
$$
Here the coefficient notation denotes the ordinary monomial basis. For a proof start at $\rho t$ and add $\rho$ modulo one until returning to $[0,\rho)$. On $0\le t<1$ this takes $b-j$ steps where $j=\mathbf1_{t\ge1-d}$, with new coordinate $t+d-j$. Before the return the arguments of $B$ have not wrapped. The polynomial identities
$$
   \sum_{i=0}^{b-j-1}B(\rho(t+i))=
            \rho^2 B(t)+Q_\rho(t+d-j)-Q_\rho(t)
                                       \qquad (j=0,1)             \tag{7}
$$
follow by expansion using $s^2=3$ and (6), with the polynomial version of $B$. Thus the difference of the two sides of (5) is invariant under the irrational rotation by $d$ and constant on $[0,1)$ by continuity in the interior and density. Choose the constant term and extend by continuity. On the rest of the $u$ circle write $u=\alpha(1+t)$ and use one further step of (2), which adds the smooth polynomial $B(\alpha t)$ on this piece. This finishes (3).

For $a\in\{0,1,2,3\}$ and $0\le t\le1$ with $d(a+t)\le1$, (5) gives
$$
            H_d(d(a+t))=d^2 H_d(t)+Q_a^*(t),\quad
        Q_a^*(t)=Q_d(t)+\sum_{j=0}^{a-1} B(d(t+j)).                \tag{8}
$$
In particular its top two coefficients are $d^3/4$ and $b_3+d^3 a$, where $b_3=-19/2+11s/2$.

## 4. Intervals and the reversed coefficient

For $x\in[0,1)$ write its greedy digits $a_j=\lfloor x_j/d\rfloor$, $x_0=x$, $x_{j+1}=x_j/d-a_j$. A legal prefix $p=a_0\ldots a_{i-1}$ has interval
$$
          x=x_p+d^i t,\qquad x_p=\sum_{j<i} d^{j+1}a_j ,
                \qquad 0\le t<l_p,\quad l_p\in\{1,1-d\}.
$$
Indeed in the full state $l_p=1$ the digits $0,1,2$ lead to the full state and $3$ to the short state. In the short state $0,1$ lead to the full state and $2$ to the short state, since $(1-d)/d=3-d$. This is precisely the exclusion of words containing $3\,2^j\,3$ for $j\ge0$. Thus **reversal preserves legality**. Intervals of each length in digits partition $[0,1)$ and each has length between $(1-d)d^i$ and $d^i$. Using closed intervals when evaluating continuous functions is harmless.

Iterate (8) on this interval. For a polynomial $Q_p$ of degree at most four,
$$
        d^{-2i}H_d(x_p+d^i t)=H_d(t)+Q_p(t).
$$
Put $A_i=[t^4]Q_p,\ B_p=[t^3]Q_p$ with both coefficients zero for the empty prefix. Appending $a$ gives
$$
            A_{i+1}=d^2 A_i+d/4,\qquad
    B_{pa}=d B_p+4d^2 A_i a + b_3/d^2+d a .
$$
This follows by replacing $t$ by $d(a+t)$ and dividing by $d^2$. In particular, with $A_\infty=d/(4(1-d^2))$,
$$
 \begin{split}
   A_i&=A_\infty+O(d^{2i}),\\
   B_p&=\frac{b_3}{d^2(1-d)}
                +\frac{1}{1-d^2}x_{\operatorname{rev}(p)}
                      +O(d^i).                                    \tag{9}
 \end{split}
$$
The errors from $A_j-A_\infty$ in the second line are bounded by $C\sum_{j<i}d^{i-1-j}d^{2j}=O(d^i)$. This records the last digits of the prefix at the highest precision in $B_p$.

Fix one piece of (3) and consider a prefix interval wholly contained in it. The normalized function is
$$
    d^{-2i}(H_d+P)(x_p+d^i t)=H_d(t)+A_\infty t^4+L_p(t)
                                            +O(d^{i/2}),          \tag{10}
$$
where $L_p$ is a cubic or lower polynomial with cubic coefficient $B_p$. Indeed Taylor expansion of $P$ at $x_p$ through second order suffices. No bound on the remaining coefficients of $L_p$ will be needed.

## 5. Four near contacts determine a long suffix

Suppose $d^{n+1}<r\le d^n$. It suffices on the piece to count length-$n$ prefixes whose intervals contain at least one point satisfying
$$
             0\le H_d(x)+P(x)\le C_0 d^{2n}.                     \tag{11}
$$
We call points satisfying (11) selected. The lower bound alone holds everywhere on the piece. Each such point has a greedy address, with the single possible exception $x=1$ counted separately. At a prefix of length $i$, its selected tails are the coordinates $t$ of its selected points.

Let $D$ be a large integer, $D\le i\le n-D$, and set
$$
             m=\lceil\sqrt D\rceil,\qquad
                   \delta=d^m,\qquad L=\lfloor D/8\rfloor .
$$
Call a prefix rich if its selected tails include four points of pairwise distance at least $\delta$. Also declare a prefix meeting the boundary of the chart piece rich, if it has any selected point. At each fixed length there are at most four of these boundary prefixes.

**Lemma 3.** At length $i$, across all rich prefixes the number of possible last $L$ digits is at most $\exp(C_1\sqrt D)$. A prefix with selected points that is not rich has at most an absolute constant $C_2$ of $m$-digit continuations with selected points.

**Proof.** Treat the boundary prefixes separately. For the others write $H_*(t)=H_d(t)+A_\infty t^4$, with $L_p$ as in (10). For some uniform $C_3$ put $\varepsilon=C_3 d^{D/2}$. Then
$$
       H_*+L_p\ge-\varepsilon\quad\text{throughout }[0,l_p],
            \qquad H_*+L_p\le\varepsilon
                                    \quad\text{at selected tails}. \tag{12}
$$
Use (10) and $d^{2(n-i)}\le d^{2D}$. Classify a rich prefix by $l_p$ and by the four bins containing four ordered, separated selected tails, using bins of width at most $c_4\delta^3$ in $[0,1]$. Fix $c_4>0$ small. There are $O(\delta^{-12})$ classes.

Let $p,p'$ be in the same class and $V=L_p-L_{p'}$. At the four selected tails $t_j$ of $p$, (12) gives $V(t_j)\le2\varepsilon$. At the corresponding tails of $p'$ it gives $V\ge-2\varepsilon$. Thus at every $t_j$,
$$
                   |V(t_j)|\le 2\varepsilon+c_4\delta^3
                                          \sup_{[0,1]}|V'| .
$$
Let $\|V\|$ be the maximum absolute coefficient. Lagrange interpolation at the four $\delta$-separated points gives
$$
        \|V\|\le C_5\delta^{-3}
                   \left(2\varepsilon+6c_4\delta^3\|V\|\right).
$$
The constant is absolute since all knots are in $[0,1]$. Choose $6C_5c_4<1/2$. It follows that
$$
             |B_p-B_{p'}|\le C_6 \delta^{-3}d^{D/2}=O(d^L).
$$
The large constant and linear terms of each individual polynomial never entered the estimate. By (9), $x_{\operatorname{rev}(p)}$ in one class lies in an interval of length $O(d^L)$. Because reversed words are legal, these left endpoints have only a bounded number of possible length-$L$ prefixes in their reversed addresses, by the length bounds of §4. This proves the suffix claim.

For a non-rich prefix the selected tails are covered by at most three intervals of radius $\delta$: take a maximal separated set. Only a bounded number of length-$m$ greedy intervals can meet these, each such interval having length at least $(1-d)\delta$. The possible continuations for the given state are a subset of these same intervals. This proves the lemma. $\square$

## 6. Counting with the last rich prefix of a block

Use positions $0,\ldots,n-1$ for the digits to be read, so a position $i$ means the prefix already has length $i$. In a consecutive block of at most $L$ positions with $D\le i\le n-D$, and with any fixed incoming prefix, the number of block words extending to selected points is at most
$$
                              \exp(C_7\sqrt D).                   \tag{13}
$$
To see this, read subblocks of $m$ positions starting at the beginning of the block. Leave fewer than $m$ trailing digits unrestricted. If all starting prefixes of the complete subblocks are non-rich, there are at most $C_2^{L/m}4^m$ choices. Otherwise specify the starting position of the **last** complete subblock with rich prefix. There are at most $L$ choices of that position. Everything in the block up to it is a suffix of the specified prefix, so Lemma 3 allows at most $\exp(C_1\sqrt D)$ such words. Allow all $4^m$ choices in this subblock. Each subsequent complete subblock has at most $C_2$ choices, because its starting prefix on these paths is non-rich. Counting the trailing digits gives (13). This argument is purely a count of prefixes. No independence of addresses or distribution of generic points is required.

Group the positions according to
$$
                     D\le\min(i,n-i)<2D
$$
with $D$ ranging over powers of two. For each large $D$ this gives at most two intervals of length at most $2D$ each, hence a bounded number of consecutive blocks of lengths at most $\lfloor D/8\rfloor$. Use (13) in their original order along the word, multiplying the uniform bounds for every incoming prefix. The bounded number of positions with small $\min(i,n-i)$ costs only a fixed factor. The logarithm of the resulting count is $O(\sum_{D\le n}\sqrt D)=O(\sqrt n)$ since the sum is dyadic.

Each final interval has length at most $d^n<r/d$. This proves the required bound for the sections. Use the finitely many charts and the quadratic lower bound along their diagonals in PorousMinima §5 to cover the set in Theorem 1. Each final interval contributes a bounded number of squares by the Lipschitz graph bound. Theorem 1 and Corollary 2 follow. $\square$

## 7. Implication for the score range

For the normalized loss interval in PricedRows Theorem 1, allow any family of at most $k^{o(1)}$ products of conjugate intervals of length $O(\epsilon_k)$, one per independently moving chain. These intervals may depend on the grid and the choices of physical bands. Prescribe the other centers within each chain by the fixed step and bounded shifts. The total length of the optimal scores so accounted for, in loss units, is at most
$$
                                  k^{-1/2+o(1)} .
$$
Indeed (1) bounds the number of joint tuples by $k^{o(1)}$, and the per-tuple bound is $O(1/\sqrt{k\log k})$. This covers the variation due to all fractional offsets in those tuples, and any equal-score switches. The conclusion also allows any fixed number of independent single columns, provided each has the same angular restriction.

The proof controls the choice of physical bands without any angular restriction. It does not assert that pressure forces every center to an angular interval of this size. Within a single band a center may still use an order-$\sqrt k$ range of diagonal shifts and an unrestricted limiting conjugate angle. Nor does zero box dimension imply finiteness of the minimum set.

### Exact checks

Run
~~~sh
python3 -B scripts/peak_paths/zero_dimension.py
~~~
The four polynomial identities (7) are checked at five distinct points each in $\mathbb Q(\sqrt3)$, sufficient for their degree. Third and fourth finite differences check the top coefficients after substitution in twelve sample cases. The address regression reverses all 564,719 legal words of length ten. The argument in §4 proves reversal for all lengths.

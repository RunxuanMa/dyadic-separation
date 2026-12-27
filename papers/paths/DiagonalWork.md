# Excluding the compressed range on the orbit of norm minus two

There is a near equality in a force estimate for $3k^2-M^2=2$. An arithmetic improvement, strict at every fixed positive scaled distance from the endpoint, suffices. We use only the geometry of **all** packings in the compressed range. The adjacent range on the larger-square side instead uses optimality in [CentralWork](CentralWork.md).

## 1. Result and position in the feasible interval

Let
$$
 s=\sqrt3,\quad \alpha=s/2,\quad
 M+sk=(1+s)(2+s)^j,\quad n=(M+1)(k+1)/2,\qquad j\to\infty .
$$
Both dimensions are odd, $\gcd(M,k)=1$ and $3k^2-M^2=2$. Use
$$
        m=M/2,\quad h_*=\alpha k,\qquad
         \ell=\frac{Mk}{\sqrt{M^2+k^2}},\qquad L=1/t .
$$
Here $T_n=1/\ell$ for large $j$ by [SurfaceMatching](../square/SurfaceMatching.md). In the square of side $L$ use unit separation, with all scores taken after rescaling to the unit square.

**Theorem 1.** For each fixed $\epsilon>0$, for all sufficiently large terms and every
$$
                         \ell+\epsilon/k\le L\le h_* ,             \tag{1}
$$
**every** packing at unit separation admits an instantaneous motion strictly increasing all contacts and respecting the walls.

**Corollary 2.** For every fixed $C>0$, and all sufficiently large terms, there are no genuine jumps at any spacing in
$$
                   \boxed{\quad\frac1{\ell+C/k}\le t<T_n.\quad}    \tag{2}
$$
Equivalently any sequence of genuine jumps on this orbit would have $k^3(T_n-t)\to\infty$. There is no positive lower cutoff on the distance to $T_n$ in (2).

The passage from (1) to (2) uses a different argument at arbitrarily small scaled distances. We give the details in §5. In terms of the packing capacity $\mathcal P(L)=L^2/\alpha+(1+1/s)L$, (2) excludes all jumps with **bounded** $\mathcal P(1/t)-n$, since $\mathcal P(\ell)-n=O(1)$ and $\mathcal P'(\ell)\asymp k$. It gives no uniform jump count at all larger sides.

## 2. Projection bounds in the reflected square

Use (2) of [SquareLift](SquareLift.md) with $A=k(L-m)/2$, $b=k(L-h_*)/2$, $B=s b$. For (1) the displacement bound there holds by [FullCount](FullCount.md) since the capacity deficit is bounded and the dimensions agree. We change the normalized coordinates $x,y$ to run from zero to one, keeping the actual square centered. Thus the physical sites are
$$
       \big(m(x-1/2),h_*(y-1/2)\big)+k^{-1}(U,V),
                    \qquad x=i/M,\quad y=j'/k ,
$$
where $j'$ is a row index. Use $P=U+sV,\ R=U-sV,\ W=(U,V)$. The affine constants $A,b,B$ will also denote their limits after extraction when applied to the limit fields. Write $D=1/s$ and
$$
                  \tau=-B/A,\qquad \delta=A D+B .
$$
In the limit
$$
  A=\frac{1}{4(s+\tau)},\quad 0\le\tau<D,\qquad
         0<\delta=A(D-\tau)\le1/12 .                              \tag{3}
$$
Indeed $k(h_*-m)=k/(sk+M)\to 1/(2s)$, whence $s A-B\to1/4$. Also $\ell-m=(3/4)(h_*-m)+O(k^{-3})$ by expansion at equal sides, so $\delta$ tends to zero at the endpoint and increases by $k(L-\ell)/\alpha$ up to $o(1)$. In particular it is bounded away from zero under (1).

### 2.1 Reflections and compactness

For the extension to the plane first set the normal components on all mirror labels exactly equal to the corresponding wall values $\pm A,\pm b$. Reflect $W$ about these values in the normal component, leaving the tangential component unchanged. After two cells the additions are $(4A,0)$ and $(0,4b)$ in the two directions. The fields are bounded on every fixed system of cells.

On diagonal steps in the extension the sum of negative directed projection increments on each fixed system is $O(1)$, and each is $O(1/k)$. Here $P$ is taken up-right and $R$ down-right. Indeed the estimates before projection hold by the argument in SquareLift §2, which uses neither sign of $b$. Projection onto walls only increases the directed linear increment on an incident diagonal. Every reflected diagonal is genuine up to reflection. On horizontal steps the same estimates hold for rightward $U$, except when crossing a vertical mirror between two labels off it. In that case the reflected horizontal step need not represent an actual pair.

The fields have a subsequence converging strongly in local integral norm, using piecewise constant interpolation. On each compact subset of a cell interior this follows from the three projected variations, each $O(k)$ there by telescoping on mesh lines, exactly as in [CutScore §2](CutScore.md). Briefly, each scalar projection changes in normalized integral by $O(r+1/k)$ when replaced by its mesh average in its own direction over distance $r$. Inside the average write this scalar as a linear combination of the other two projections and average each in its own direction at the same cost. The resulting double averages on parallelograms are compact for fixed $r$ by the translation bound on their boundaries, since each pair of directions gives a mesh basis. Let $r\downarrow0$. Boundary strips cost arbitrarily little by boundedness. This also shows independence of the interpolation on elementary cells.

In the limit $P$ is nondecreasing up-right and $R$ down-right along almost every line of slope $s$ and $-s$, respectively. This follows by summing against smooth nonnegative tests, since the bound on total negative projection divided by $k$ tends to zero. A distributional inequality in one direction gives one-dimensional monotonicity by slicing, or by convolution. Also $U$ is nondecreasing along almost every horizontal line **across the mirrors as well**. Near a vertical mirror restrict the horizontal sum to the alternate rows containing labels on that mirror, so there is no artificial step. Their interpolation over two row heights has the same weak limit by strong integral convergence, first approximating by a smooth field and using the factor-two bound on sampling. The argument is local to one vertical mirror, so it also works when $M$ is odd.

### 2.2 The trace and one crossing

At a horizontal mirror $y=q$, $q\in\mathbb Z$, take the symmetric trace of $U$ in the following sense. Average over $q-\eta<y<q+\eta$ and take the weak limit in $x$ as $\eta\downarrow0$. Denote the result by $f_q$. It is nondecreasing and
$$
        f_{q+2}=f_q,\qquad f_q(x+2)=f_q(x)+4A.                    \tag{4}
$$
The symmetric trace of $s V$ is $(2q-1)B$ by reflection.

For existence and the precise meaning on a ray, take $P$ along the lines $x=r+D(y-q)$. For almost every $r$ the one-sided limits exist by monotonicity. Their arithmetic mean equals the symmetric trace evaluated at $r$, in the weak sense just given. Indeed one can shift the smooth test in $r$ by $O(\eta)$ at a cost $O(\eta)$ using boundedness. Thus $P$ has that trace, and subtracting the vertical trace gives existence for $U$. The same reasoning with $R$ gives the corresponding identity for down-right rays. Identities involving the monotone functions can be used at continuity points or almost everywhere. In particular we have not assumed any convergence of the actual wall-row displacements.

In $q<y<q+1$ the following holds almost everywhere on each up-right ray, for almost every initial $r$:
$$
 f_q(r)+(2q-1)B
    \le P(r+D(y-q),y)
    \le f_{q+1}(r+D)+(2q+1)B .                                    \tag{5}
$$
Indeed the means of the two one-sided values at the two ends bracket the whole segment. Going down-right instead gives the analogous estimate for $R$, with $f_{q+1}, f_q$ in that order and the vertical terms negated. The successive intervals for any one ray meet at their common trace value. Their **widths** are at most
$$
                      G_p=4A(p-n'\tau)                            \tag{6}
$$
for any positive integers $n',p$ with $p>n'D$. To prove this, apply the endpoint inequality of (5) over the next $2n'-1$ crossings. By (4) and horizontal monotonicity,
$$
      f_{q+1}(r+D)
                   \le f_q(r+2n'D)+(4n'-2)B
                   \le f_q(r)+4pA+(4n'-2)B .
$$
Subtract $f_q(r)$ and add $2B$ to get (6). The estimate for $R$ follows by reflection. This calculation depends on the period **two**, with no assumption that the two traces in one period coincide.

## 3. A sharp arithmetic estimate

Choose $n',p$ from
$$
            n_i+s p_i=(1+s)(2+s)^i,\qquad i\ge0 .
$$
Then $3p_i^2-n_i^2=2$ and $p_i>n_i D$. We can choose $i$ depending only on $\tau$ so that $G=4A(p_i-n_i\tau)$ satisfies
$$
                     G^2\le 6\delta(1-4\delta)<6\delta .            \tag{7}
$$
For details put
$$
         r_i=\frac{n_i+p_i}{n_i+3p_i}
              =\frac{p_{i+1}-p_i}{n_{i+1}-n_i},\qquad r_{-1}=0 .
$$
The $r_i$ increase from $1/2$ to $D$ since $n_i/p_i$ increases to $s$. On $r_{i-1}\le\tau\le r_i$ use the $i$-th pair. After multiplying the first inequality of (7) by $(s+\tau)^2$ it reads
$$
           (p_i-n_i\tau)^2
                   \le \tfrac32(D-\tau)(s-D+2\tau).
$$
The right side is concave, the left side convex. At $r_i$, the left side minus the right side is $(3p_i^2-n_i^2)(3p_i^2-n_i^2-2)/(n_i+3p_i)^2=0$. Equality holds at $r_{i-1}$ since consecutive affine expressions coincide there. At zero for $i=0$ it holds as well. This proves (7). The strict improvement for fixed $\delta>0$ matters. Along the successive vertices the ratio $G^2/(6\delta)$ approaches one.

## 4. Using the bounds at actual loaded sites

Suppose there is a counterexample to Theorem 1 along a sequence. Take the nonnegative self-stress of [CentralWork §1](CentralWork.md), with the notation there. Thus $\sum l=L$, the sum of the four wall forces is two, and
$$
          \frac1{2k}\sum l|\Delta W|^2=2 A B_x+2 b B_y .           \tag{8}
$$
Here and in the finite sums below use the **original** $W$, including any retreats from mirror lines. No boundedness of the number of highly loaded contacts is assumed.

We need a transverse use of (5). On up-right contacts we will control **$R$**, on down-right contacts **$P$**, and on horizontal contacts **$R$**. For each type take a limit of the measures assigning mass $l/L$ to the contact midpoint in normalized coordinates together with the two endpoint values of $W$. We can assume these three weak limits exist by boundedness. Denote the chosen scalar by $S$, either $P$ or $R$. Then almost everywhere for each limiting measure the two values satisfy
$$
 \begin{array}{ll}
                  |\Delta S|\le G &\text{in }0<y<1,\\
                  |\Delta S|\le 2G&\text{at }y=0,1 .
 \end{array}                                                       \tag{9}
$$
The second line matters only for horizontal contacts.

Here is the proof. A line cutting the physical square and missing the sites transmits at most two units of force in its normal direction. Sum the equilibrium equations on one side and project on the normal. The contributions of crossing contacts have one sign. Therefore among a family uniformly transverse to parallel lines, the sum of $l$ in any normalized strip of width $r$ parallel to them is $O(kr+1)$. Indeed integrate the cut inequality across the strip enlarged by one physical unit on each side. A transverse contact contributes its load times the square of its normal component, which is bounded below by a fixed multiple of its load. The estimate applies with the lines of $S$ and also with their finite-mesh directions. Thus projection of a limiting contact measure onto the intercept of the $S$-lines has bounded density. We can omit every intercept at a discontinuity of any of the endpoint functions in the finitely many applications of (5), and every null set of intercepts in those comparisons. We can also omit both vertical sides for all types, and the horizontal sides for diagonal contacts.

At such a remaining support point in the interior, use the interval (5) for $S$ in this cell. At a horizontal side use the union of the intervals on the adjacent two segments of the ray. This is one interval since the endpoint traces coincide there. We show that both recorded values belong to the specified interval. Suppose one value exceeds the upper bound by a fixed positive amount. By continuity at the selected intercept, for every contact in a sufficiently small open neighborhood in the space of locations and endpoint values we retain a fixed excess over the limiting upper bounds for all nearby rays. This neighborhood has positive limiting mass. Propagate the large value from its endpoint a sufficiently small fixed fraction of $k$ steps **forward** in the direction of $S$. The projection loss per step is at most $C/k$ on the divided scale. The paths can stay off the vertical sides. In the case of a horizontal side, paths can cross that mirror, using the reflected extension, and are kept in the two adjacent cells. The finite slope tends to the limiting slope, so all these steps are in the indicated neighborhood of ray intercepts.

If the starting site itself lies on a horizontal mirror with a nonzero retreat, the comparison still holds starting with its actual value. For example for $P$ going up-right, at the bottom use the actual first step, and at the top set the normal component to the mirror value, which increases $P$, before taking the reflected step. For a lower violation propagate backwards, reversing these choices and signs. Reflection gives the rule for $R$. At intermediate mirror sites the projected comparison of §2.1 applies directly.

There must be $\gg k$ distinct parallel mesh lines used by these paths. Indeed the participating loads have sum $\gg k$, but those with endpoints on a single such line have sum $O(1)$ by transversality. The disjoint propagations thus give $\gg k^2$ sites with a fixed violation of the upper bound, impossible by strong integral convergence and (5). In using that convergence one can discard the $O(k)$ sites exactly on a mirror. A lower violation is impossible by the same argument backwards. This proves (9).

Let $w_H,w_D$ be the limiting fractions of load on horizontal and diagonal edges, respectively, summing to one. On each contact $e\cdot\Delta W=O(1/k)$ for the original unit direction $e$. For all three choices in (9) this gives
$$
                   |\Delta W|^2=(\Delta S)^2/3+o(1).
$$
For example on an up-right contact $\Delta P=o(1)$ and $\Delta R=2\Delta U+o(1)$. Thus the limit of the left side of (8) is at most
$$
                      \frac{\alpha G^2}{6}(4w_H+w_D).
$$
The limit of the right side is exactly
$$
       2A w_H+\tfrac12(A+3b)w_D
                      =2 A w_H+\alpha\delta w_D
$$
by (2) of CentralWork. But $\alpha G^2/6<\alpha\delta$ by (7), and $4\alpha\delta\le 2A$ by $B\le0$. This is a strict contradiction even if all the limiting work could come from horizontal contacts at the walls. This proves Theorem 1. $\square$

## 5. Joining the three ranges without a cutoff at the endpoint

Suppose there are jumps in (2) on an infinite subsequence. Pass to a limit of $u=k(L-\ell)$, in $[0,C]$.

* For a positive limit and $L\le h_*$, Theorem 1 applies with a fixed $\epsilon$ below that limit. For $L\ge h_*$ use [CentralWork Theorem 1](CentralWork.md), since $k(h_*-m)\to1/(2s)>0$ and both allowances are bounded. A strict motion at a maximizer gives scores arbitrarily close to the optimum at strictly larger spacings. If its spacing is already greater, no motion is necessary.
* For limit zero use [RegularLevels Theorem 1](RegularLevels.md). This is a primitive orbit with parameter $3k^2-M^2=2$, so $2\theta=1/s<1$. No positive integer order can meet the test $2\theta(1-\delta')>h$ there, where $\delta'$ denotes the window length in that test. Thus its set $\mathcal C$ is empty. In particular part 3 there covers **all** of $(0,T_n)\cap[(1-c/N)/\ell,1/\ell]$ for some $c>0$ and $N=2Mk$. Now $N(1-\ell t)=N(L-\ell)/L\to0$. This covers our sequence no matter how fast it approaches $T_n$.

This last step uses the finite exclusion theorem including [GridMotion](GridMotion.md), not just the limiting profile or uniqueness at $T_n$. The larger norm examples in [NineOrbits](NineOrbits.md) have genuine jumps at distance $\Theta(k^{-7})$ from the packing endpoint. They illustrate why stopping a fixed scaled distance short of that endpoint would not justify (2). $\square$

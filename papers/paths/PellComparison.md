# Contracting physical displacements and expanding row angles

Consider the optimal values of [PricedRows](PricedRows.md). The width bound for one physical band still allows an order-$\sqrt{k/\log k}$ range for the first center of **each** chain. In this note we compare choices for all chains together. An integer map takes two tuples to a third one. To bounded error the physical tuple moves partway from the first to the second, while the angles move beyond the second. In particular the first moment of every law on the new tuple can be paid for out of a sufficiently large difference of the two scores.

## 1. Two types of small intervals

Fix a primitive even ordinary seed of order $h>4$ divisible by four. Use $D=3h^2-b^2$, $N=2Mk$, $G,e$, the spacing $t(d)$ with $d=\Gamma(t)/(Ge)$, and the normalized loss $\mathcal L_k$ of PricedRows. Put
$$
 W=\sqrt{k/\log k},\qquad \epsilon=1/W,\qquad
                 \omega=\epsilon^2,\qquad \rho=W/k.
$$
Use $\lambda=2+\sqrt3$. Take $c>0$ sufficiently small as there and $0<\eta<c$. Write $(d,L)$ for the graph of **both** the optimal loss and its right trace, at internal spacings at least $t^0$, restricted to
$$
                  \eta/\log k\le L\le c/\log k .                 \tag{1}
$$
Do not include the vertical segments between the two values. In the right trace use strictly feasible packings as close in score as necessary.

**Theorem 1.** This graph is contained in the union of two families of strips. Each family has at most $\exp(C\sqrt{\log k})$ members.
* Intervals in $L$ of length $C\rho$, with unrestricted $d$.
* Intervals in $d$ of length $C\omega$, with unrestricted $L$.

Moreover one can use the **same** first family and the same lower endpoints of the second family to retain a finer comparison. At a point outside the first family take the finite laws and angles of PricedRows. If they give an upper estimate $d\le D(S^k,y^k,u)+E$ with $E\ge0$, then in its assigned strip, of lower endpoint $d_0$,
$$
              0\le d-d_0\le (1-\lambda^{-1})^{-1}E+C W/N .                           \tag{2}
$$
For example when using [PairedTests](PairedTests.md) with some minimizing test of spread bounded below, this gives $O(W/N)$ instead of $O(\omega)$. Here and in (2) the finite radius and constants for the chosen comparisons are fixed before taking the cover. All bounds may depend on them and the seed and margins.

Thus after omitting a set of losses of total length $k^{-1/2+o(1)}$, the total length required in the spacing variable is at most $k^{-8+o(1)}$. With the finer comparison just mentioned the corresponding length is $k^{-17/2+o(1)}$. Indeed $dt/dd\asymp k^{-7}$ by [ThinPressure (1)](ThinPressure.md). This compares with $O(k^{-15/2}\sqrt{\log k})$ for the entire range from PricedRows. No assumption on equality or separation of the limiting row orbits is used in the first bound.

### A slope consequence

For almost every spacing in the range write $L(d)$ for the loss as a function of pressure. For each $\xi>0$, the contribution of the portions with $0\le L'(d)\le k^{1-\xi}$ to the continuous increase in (1) is at most
$$
                        k^{-1/2+o(1)}+k^{-\xi+o(1)}.              \tag{3}
$$
On portions with the finer comparison one can use $k^{3/2-\xi}$ instead. This follows by integrating the derivative on the pressure intervals and using monotonicity on the preimages of the loss intervals. At fixed $k$ there are finitely many analytic pieces by Paper II. Equivalently, if no loss in (1) is skipped by a genuine jump, a fraction tending to one of this loss must pass at greater rates. In the original units of the derivative of $F_n$ these lower rates have orders $k^{7-\xi}$ and $k^{15/2-\xi}$ respectively. In using the second assertion one restricts the accounting to the indicated portions of the graph.

## 2. A lattice identity

Put $s=\sqrt3$, $\lambda=2+s$ and $\alpha=2-s$. Use $z=(s-a_0)/D$ as in [AllLevels](AllLevels.md), so $a_0$ is an integer with $D\mid a_0^2-3$. If $w,n$ are integers and $v=zw-n$, set
$$
 \begin{pmatrix}w'\\n'\end{pmatrix}=
 \begin{pmatrix}2-a_0&-D\\(a_0^2-3)/D&2+a_0\end{pmatrix}
          \begin{pmatrix}w\\n\end{pmatrix}.
$$
Explicitly, if $p$ is from EvenReturns (1), take $a_0=(b-Dp)/h$. Indeed $bp\equiv-1\bmod h$, $D\equiv-b^2\bmod h$ and $\gcd(h,D)=1$. This gives integrality and $a_0^2\equiv3\bmod D$. Also $hz-p=(sh-b)/D=e$. The determinant is one. Direct substitution gives
$$
              w'=\alpha w+Dv,\qquad zw'-n'=\lambda v .           \tag{4}
$$
We will use $w$ for the difference of two **actual integer indices**. By [ResidualModes (9)](../square/ResidualModes.md) with $g=1$, the actual conjugate step satisfies
$$
 \zeta=T/N=z+\frac{(sk-M)^2}{DN}=z+O(N^{-2}).
$$
With $|w|\le C W$ and $v_k=\zeta w-n=O(1)$, this gives
$$
         w'=\alpha w+O(1),\qquad
         \zeta w'-n'=\lambda v_k+O(W/N^2).
$$
The constants in the first error may grow with the seed. Both identities apply to any integral linear combination of the differences with the same combination of the corresponding lift integers.

## 3. Grouping data and constructing the third tuple

Use the common half-period convention and exact center chains $C_{i+1}=C_i+T$ of [GridPressure §1](GridPressure.md). Breaks have $T-(C_{i+1}-C_i)$ positive and sufficiently large in steps, with fixed choices of lifts. Regard all the angles as lifted into a bounded interval, using the regular perturbations of size $O(1/N)$ and exact reflected angles. Only the first center and first angle of each independent chain are needed.

Here are the uniform choices behind the argument. We can use fixed bounds on the profile radius, the adjustment from the actual medians, the constants in PricedRows (4) and the angle margins of GridPressure §1. We also require a large fixed minimum break margin, sufficient for all the fixed-radius constructions below. Use a finite collection of bounds. For each sufficiently large integer $m$ allow radius, adjustments and error constants at most $m$, margins between distinct chains at least $m^2$ in steps, and the angle separations of GridPressure §1 with the constant for endpoint distances decreased if needed. At stage $j$ accept the union of these choices through $m=j$. If no stage suffices eventually, take a sequence on successively larger grids failing these unions with $j$ tending to infinity. PricedRows gives extracted data with fixed bounds and diverging break margins. Choose one fixed $m$ large enough for those bounds. The extraction eventually meets the fixed threshold $m^2$, contradicting the failures. Thus a finite union suffices. Record the chosen $m$ in the group. This use of a union is essential to the argument since divergence of break margins gives no rate at a growing threshold. For precision about the use of [GridPressure §5](GridPressure.md) with a fixed break margin, the cut neighborhoods for the short and long formulas there occupy at most $R+2$ steps on each side. A break longer than $2R+6$ separates those neighborhoods. Distinct translated row groups and row groups versus centers are already separated by order $k$ in steps. The rounding of non-row times and the end strips in that proof allow arbitrary differences of consecutive pure endpoints, including zero. Hence no estimate in the lower construction needs further growth of the break margin. In particular $m^2$ leaves room for the bounded errors in (4) for large fixed $m$. The same choice works when the refined extraction of PairedTests is included. Keep the radii separate in this grouping. The argument also allows any larger fixed threshold depending on $m$ at each choice.

Group the data of the graph by chain partition, radius, lifts and the physical band of each center, using [ZeroDimension Corollary 2](ZeroDimension.md). The lift conventions can be fixed using small neighborhoods of the limiting first sites, so there are only boundedly many choices in addition to the band data. A bounded enlargement of the bands suffices for the center adjustments. Their joint count is $\exp(O(\sqrt{\log k}))$. Within such a group the difference of corresponding centers is $O(W)$ in steps. Indeed the original band width is $O(\sqrt k)$ and
$$
                    |\Psi_{C_i}|\le C W/k                         \tag{5}
$$
by [SecondSeparation (8)](SecondSeparation.md). Between two such centers the derivative of $\psi$ in the physical diagonal direction is uniformly positive and $\Psi=\psi+O(1/k)$ by [PhysicalPrices §2](PhysicalPrices.md). This proves the claim, working in local lifts. It also gives (5) throughout the intervening indices and any bounded enlargement.

Refine the groups to keep the finite subdivision of OrderedPressure (6) fixed. Use the assignment of each row and its adjacent comparisons to a slot and a lift, and the order of all marks and endpoints, including the beginning of high. The time lift has period one with the prescribed change of slot. It suffices to compare boundedly many lifts since we use a fixed list, bounded angles and bounded time ranges in a period. We can work with actual real times in the lifted gaps without cutting them at time zero. In particular the required differences are affine in the sites and angles. For each comparison involving a mark record the sign of its difference and, for a nonzero difference, an interval
$$
                       [(1+\gamma)^j,(1+\gamma)^{j+1})
$$
containing its absolute value, with $\gamma=1/100$. These differences have size at least $c_0/k$ when nonzero, by GridPressure §1. A forced equality within a chain is an identity in its angle. The refinement thus costs at most a polynomial in $\log k$. For pure endpoints, the orders within each of $A_i=-S_i^k$ and $B_i=l-S_{i-q}^k$ are given by the order of sites in successor indices, including ties within chains. Cross comparisons have nonzero limiting margins. Indeed modulo one the differences between entries of $S^*$ belong to
$$
                 \{0,R,1-R,1/2,1/2-R,1/2+R\},\qquad
                            R=(s-1)/2 ,
$$
which omits $l\bmod1=2R$.

Take any two data sets in one resulting group, denoted by subscripts 1 and 2. For every independent first center take $w=C_2-C_1$, with the integer $n$ chosen so that its angular difference is $\zeta w-n+O(1/N)$ in the assigned lifts. Take as third center $C_3=C_1+w'$ from (4), completing the chains by exact $T$ steps and reflecting them. The new angles are taken at these actual conjugates, with the same allowed regular perturbation. In suitable lifts
$$
 \begin{split}
 C_3&=(1-\alpha)C_1+\alpha C_2+O(1),\\
 S_3^k&=(1-\alpha)S_1^k+\alpha S_2^k+O(1/N),\\
 y_3^k&=(1-\lambda)y_1^k+\lambda y_2^k+O(1/N).
 \end{split}                                                       \tag{6}
$$
These are componentwise statements, with the first two applying throughout the chains. The new tuples have the required break margins by the first line. The formula for the reflected angle in the real table is $-z-y$ after reversing the chain, up to a choice of lift. At grid level $T^2=1\bmod N$ makes the effect of moving within a chain by boundedly many $T$ steps just $O(1/N)$ in this formula. This explains why the third line is valid also for the reflected data. By the second line and $\|S_1^k-S_2^k\|=O(W/N)$, every recorded mark comparison is extrapolated with coefficients $1-\lambda,\lambda$ up to $O(W/N)=o(1/k)$. The ratio bound defining the group preserves its sign and at least nine tenths of its smaller absolute margin for large $k$. This includes comparisons on reflected chains with either sign of the moving angle. The resulting tuple has all separations needed by GridPressure Theorem 2, which only needs sufficiently large constant margins in steps for marks. Its pure endpoints have the required order as well. Thus all three tuples have **the same** permitted laws and the same linear constraints on the dual variables for each such law.

## 4. Comparing with the global optimum

For one group, suppose $L_2-L_1>C_0\rho$ with $C_0$ sufficiently large. Then $d_1\le d_2$ by monotonicity, including the trace conventions. Use the law $u$ at the second point on each of the three tuples, and put $D_j=D(S_j^k,y_j^k,u)$. If some $D_j$ is small or negative no lower construction is needed at that tuple.

Write $B_j^0=\sum_{i<h/2}p_{C_{j,i}}-p_k^\circ$. By (5), bounded offsets and PricedRows (4) we have $L_j=B_j^0+O(\rho)$ for $j=1,2$. At tuple 3 the first line of (6) gives
$$
           B_3^0\le (1-\alpha)B_1^0+\alpha B_2^0+O(\rho).
$$
Indeed over each intervening interval the increments of $P$ are within $O(1/k)$ of the nondecreasing values of $\psi$ along that diagonal. Thus the piecewise linear interpolation of the price is within $O(W/k)$ of a convex function there. A bounded additional shift costs $O(\rho)$ by (5). Whenever $D_j$ is bounded below by a positive constant, GridPressure Theorem 2 with PricedRows §4 constructs a strict competitor at $t(D_j-C/N)$ with loss $B_j^0+O(\rho)$.

Since $d_1,d_2\to D_*>0$, we conclude
$$
                 D_1\le d_2+C/N,\qquad D_3\le d_2+C/N .
$$
In fact both constructed scores would beat the score at point 2 by choice of $C_0$. For the first tuple we will use a common lower pressure endpoint. The law from tuple 2 at tuple 1 can change the price there by $O(\rho)$, so use an earlier point of the graph **in loss** to set a common pressure endpoint, as follows.

Choose a point in each nonempty group with loss within $\rho$ of the infimum and call it point 1. Enclose every loss within $(C_0+2)\rho$ of that infimum in the first family. For this group let $d_0$ be the infimum of the pressures at points in the group outside that loss interval. If none remain, omit the second strip. The loss at tuple 1 with any allowed law beats **every** remaining point, so $D_1\le d_0+C/N$. This use of a discarded interval is essential to avoid an unsupported comparison with the first point at its own score.

By OrderedPressure Proposition 2 on the common subdivision, take a maximizing dual vertex for tuple 2. It is feasible at tuples 1 and 3, and its objective is affine in the site and angle coordinates with bounded coefficients. Indeed the matrix is fixed and the right side is bounded at fixed radius. By the last line of (6) and the bound $O(W/N)$ on all site changes, evaluating this same affine function gives
$$
 D_2\le (1-\lambda^{-1})D_1+\lambda^{-1}D_3+O(W/N)
     \le (1-\lambda^{-1})d_0+\lambda^{-1}d_2+O(W/N).
$$
Thus $d_2\le D_2+E$ gives $d_2-d_0\le (1-\lambda^{-1})^{-1}E+O(W/N)$. This gives (2), with the fixed multiplier on $E$. Taking $E=O(\omega)$ by PricedRows proves the strip estimates. $\square$

This comparison does not bound the loss that can be filled by branches of arbitrarily high slope in the remaining strips.

## 5. A restriction on the angles of all cheaper tuples

We give the form of the comparison that keeps directional information. Use the groups from §3. At a point 2 let $u$ be **any** law on the group's rows satisfying the comparisons. In (6)–(7) of [OrderedPressure](OrderedPressure.md) take any feasible dual variables of bounded size at this law. On the common subdivision their objective is
$$
             H(S,y)=H_0+B\cdot S+P\cdot y .
$$
Here $y$ comprises just the independent lifted angles, with reflection already substituted. The constants in this section can depend on the fixed bound on the dual variables. There is a uniform such bound if only vertices are used. Suppose
$$
                           H(S_2^k,y_2^k)\ge d_2-E,\qquad E\ge0 .
$$

**Proposition 2.** For **every** point 1 in the same group with $L_1<L_2-C_0\rho$ one has
$$
 -E-O(W/N)\le P\cdot (y_2^k-y_1^k)
                     \le E/(\lambda-1)+O(W/N).                   \tag{7}
$$
If point 1 is the representative of the discarded low end and point 2 remains, the lower bound can be increased by $d_2-d_0$. In particular, if the vectors $P$ at point 2 of dual objectives within $E$ from below include a square matrix of columns $P$ spanning the angle space with uniformly bounded inverse, all these cheaper points have angles in one box of side $O(E+W/N)$.

**Proof.** Both $H(S_1^k,y_1^k)$ and $H(S_3^k,y_3^k)$ are at most $d_2+C/N$ by the construction and score comparison of §4, since they are lower bounds on their respective table values. For the stated representative use $d_0+C/N$ for the first one. Subtract the lower bound at tuple 2. The two differences in angle terms are $-P\cdot(y_2^k-y_1^k)$ and $(\lambda-1)P\cdot(y_2^k-y_1^k)+O(1/N)$ by (6). All site changes cost $O(W/N)$. The last assertion follows by applying the inverse transpose. $\square$

In fact if the angles are in a box of side $O(1/W)$, only a bounded number of center tuples in this group is possible. Along a band the differences are $\zeta w$ modulo one to $O(1/N)$, with $|w|\le C W$. For $w\ne0$ they are separated from zero by at least $c'/W$ by bad approximability of $z$ and (4). Use each independent angle and complete its chain.

For example fix $E\le C\omega$ and a bound on the inverse of a square submatrix. The total length of **losses** in (1) at points admitting such a full-rank witness is at most $k^{-1/2+o(1)}$. In each group take a point with such a witness within $\rho$ of the supremum of their losses if the set is nonempty. Except for an interval of length $(C_0+1)\rho$, all those points are cheaper in the required sense. Use the box conclusion and then PricedRows (4) or [ZeroDimension §7](ZeroDimension.md). The same proof covers the losses of *all* sufficiently cheaper points in these groups, regardless of the witnesses at the cheaper points. We have no general full-rank assertion. In particular, an angular face of positive dimension can leave displacements undetected by (7).

## 6. An infinite family where the whole loss comparison applies

There is a parity restriction in using the example of [ThinPressure §5](ThinPressure.md). Set
$$
          b+3+s(h+1)=(4+3s)\lambda^{2m},\qquad m\ge1
                         \text{ odd}.
$$
Indeed on the shifted coordinates $(x,y)=(b+3,h+1)$ the step is $(7x+12y,4x+7y)$, hence $y\equiv3(-1)^m\bmod4$. This gives $4\mid h$, and $b$ is odd. The cycle modulo 17 of ThinPressure proves coprimality. The norm of the shifted pair is 11, so
$$
        sh-b=3-s+11/(x+sy).
$$
Thus $b>h$, the open strip of EvenReturns holds and $0<a<1/1500$ for all sufficiently large $m$, where $a=l-2s/(sh-b)$. Fix such a seed of sufficiently large order, then let $M+sk=(b+sh)\lambda^j$ for **all** large $j$. The pressure interval $0\le d\le1$ is internal by [ExtraRows Theorem 1](ExtraRows.md), the loss starts at zero and ends above a fixed positive number in our units. Hence (1) is traversed, allowing gaps due to jumps. Theorem 1 and Proposition 2 apply to both traces throughout (1).

For clarity, these are different orbits. The positive values of $sh-b$ are strictly decreasing here, and the ratio of the strip endpoints is $2<\lambda$. Translation of the exponent changes this quantity by an integral power of $\lambda$. The norm parameters also grow without bound. Two distinct seeds here give only finitely many equal populations. In fact
$$
                n_j\sim (b+sh)^2\lambda^{2j}/(8s).
$$
Infinitely many equalities would force bounded exponent differences and then a fixed difference on a subsequence, contradicting the ratio test. Thus if infinitely many such seeds each gave jumps at every sufficiently large exponent, **any fixed** $R$ of them would give
$$
       \liminf_{X\to\infty}\frac{A(X)}{\log X}
                       \ge R/\log(7+4s).
$$
This arithmetic uses no common starting exponent across the infinite family. The premise about genuine jumps remains open. In particular, the narrow pressure strips in Theorem 1 still allow rapid continuous variation.

### Exact arithmetic checks

Run
~~~sh
python3 -B scripts/peak_paths/pell_comparison.py
~~~
This checks the lattice identities on generators, the finite conjugate step from the modular inverse, the error expression, and signed comparisons with the two different scale factors. The sample includes 50 members of the shifted family. There are 149 distinct seeds, 596 grids, 12,516 lifted differences and 100,128 signed comparisons. The comparisons use synthetic margins to test the rounding argument. Neither the extremality of a packing nor any jump is inferred from the regression.

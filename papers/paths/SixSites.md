# A second sequence with a square-root number of genuine jumps

**Theorem.** Let
$$
       M+sk=3s(2+s)^j,\qquad s=\sqrt3,\qquad
       n=(M+1)(k+1)/2 .
$$
There is a constant $c>0$ such that for every sufficiently large integer $j$, at least $c\sqrt n$ different interior spacings have
$$
                       F_n(t)-F_n(t+)>c/\sqrt n .                 \tag{1}
$$
They occur in a window of width $\Theta(k^{-8})$ and their total size is bounded below by a positive constant. This gives new populations in addition to the four orbits of [FourOrbits](FourOrbits.md). In particular it is the first of these square-root constructions with a nontrivial common divisor of the grid bounds.

We prove the score and jump assertions here. The analytic separation estimates are proved in [SixGrid](SixGrid.md) using [LayerTests](LayerTests.md). All assertions are asymptotic. No sample computation of a packing is needed to certify an optimum.

## 1. A discrete score comparison

Use SixGrid throughout. In particular $A$ is the finite atom mass and $A_*=3/(2/\sqrt3-1)$ its limit. Put $c_{27}=27s/128$, $\alpha=s/2$ and
$$
       H(b)=-6 c_{27} A_*\Phi(b/s,b),\qquad
       M_0(b)=\max_{0\le x\le b}H(x),\quad b\ge0.
$$
Write $G_k(q)$ for the linearized gain of the reference in SixGrid §7 with masses $A$ at $c-P,c+Q,c+2Q+P$ and their reflections, where $c=(2,Z/2-q)$. Define this for all integers $0\le q\le Ck$ for any fixed $C$. It is a score expression, with no requirement that the reference be feasible at a particular spacing.

Precisely, take the force $\Psi_I$ of [InfiniteJumps (4)](../square/InfiniteJumps.md) on the three-layer reflected grid. This is $W_x/v+2\xi W_y$, with $W$ the outward mean of unit directions at the lattice sites, wall normals set to zero and tangents doubled at a single wall. Here $\xi$ is the vertical component of the first basis vector in CornerScale (6). With $f^0$ the odd primitive of the signed reference set
$$
                G_k(q)=\frac{nB}{4\ell}\sum_I\Psi_I f^0_I .
$$
Then, uniformly over the indicated lists,
$$
 \begin{split}
    G_k(q)&=H(q/k)+o(1),\qquad |G_k(q+1)-G_k(q)|=O(1/k),\\
    k\,(G_k(q+1)-G_k(q))&=H'(q/k)+o(1)
                     \quad\text{on compact intervals off walls}.
 \end{split}                                                       \tag{2}
$$
Off walls means neither $b/s$ nor $b$ is integral.

For the first formula use the linear part of [CycleGrids §4](CycleGrids.md) or the proof of (9) there. It applies to the signed reference because only bounded primitives, bounded total variations along $P$, reflected symmetry and zero wall normals are needed for that linear formula. Every reference position tends, up to periods, opposite signs and $O(1/k)$ errors, to $(q/(s k),q/k)$, by SixGrid (14) and the physical indices there. The primitive $\Phi$ is invariant under simultaneous sign reversal by its equation and zero mean.

We record a cancellation used for the other claims. On a segment of a layer, the sum of $\Psi$ is $o(N)$ uniformly, including complete layers. Indeed on the period-two torus the physical step is $(1/M,1/k)$. Uniformly in the initial position the sum of each fixed nonconstant character on a segment of length at most $N$ is $O(k)$ by irrationality of $s$ and the geometric sum. Approximate the reflected limiting force by continuous functions away from a small strip about the walls, bounding the strip by a continuous majorant. The limiting mean is zero by oddness. The grid force converges uniformly off the strip by the distance-kernel Riemann estimate of [VacancyScore §2](../square/VacancyScore.md), and is uniformly bounded everywhere including the walls. This proves the claimed cancellation. In particular a bounded number of segments with weight of supremum and variation $O(1/N)$ contributes $o(1)$ in the force sum.

When $q$ increases by one, the first three jumps of $f^0$ shift one step earlier, contributing $A$ at each of their old mass indices. The other three move one step later with opposite contributions at the reflected arguments. The signed interval formula for $H^0$ gives exactly the corresponding change in the $Q$ difference. Indeed moving a mass one step earlier adds $A$ to its primitive at the old index, shortening the outgoing interval at its end and lengthening the incoming one at its start. The mean is unchanged by reflection. Thus there is no unknown layer term. All the force changes are evaluated at bounded offsets of those physical locations. This gives the first difference bound and, off walls, its limit after multiplication by $k$. To check the sign and normalization put
$$
       \psi=2\partial_x\mathcal U+(2/s)\partial_y\mathcal U
$$
for the reflected potential in VacancyScore. The first three arguments are on the negative ray modulo periods, so the limit is $-6c_{27}A_*\psi(b/s,b)/\alpha$. By InfiniteJumps (7) and the line integral there this is $H'(b)$. In particular $H$ is Lipschitz and is continuously differentiable off walls.

### 1.1 The gains in a bounded window

In the lower construction of SixGrid Proposition 2 the gain is $G_k(q)+O(1/k)$. For every competitor of Proposition 1 it is also
$$
                           S-S(X)=G_k(q)+O(1/k).                  \tag{3}
$$
More precisely, suppose $q/k$ is in a compact interval off walls and the phase of $\mathcal I c$ has limit outside the finite exceptional set of SixGrid §6. Then
$$
       \limsup\left[k\,|S-S(X)-G_k(q)|
                     -\frac{1-1/\sqrt2}{3}|H'(q/k)|\right]\le0 .   \tag{4}
$$

Here are details of the errors. The Taylor remainder in the score is $O(k^{-2})$ as in InfiniteJumps §2. In Proposition 1 the total wall retreat in enlarged units is $O(B/k)$. Indeed restoring normals on an incident diagonal increases its squared length by at least a fixed constant times the retreat, since both original components stay bounded away from zero. Sum the restored squared excess over all such edges, using (5)–(6) of SixGrid. Their indices are at distance $\gg k$ from the centers, so their total absolute mass is $O(1/k)$ by the first moment bound. The normalized penalties contribute $O(1/N)$ in total and the term from $\Gamma$ is no larger. The same estimate applies in the reflected directions. All walls are covered and this gives the retreat bound, hence score error $O(k^{-2})$. The linear expression for either gain is consequently $(nB/(4\ell))\sum\Psi_I f_I$ up to $O(k^{-2})$.

For the lower construction $\|f-f^0\|_\infty=O(1/N)$ by SixGrid §7. For the upper estimate $\sum|f-f^0|=O(1)$ by SixGrid (7) and the bounded center offsets. These prove (3). For the refinement, on the arcs at distance at least $\alpha_0 k$ from the centers, where $\alpha_0$ is the small constant in SixGrid §5, the primitive difference has supremum and variation $O(1/N)$ by (7), (19) there, also for the bounded change of reference. Thus this part costs $o(1)$ in the unscaled force sum by the segment cancellation above. Between fixed offsets $2R_0+10$ and $\alpha_0 k$ the sum of the absolute primitive differences is $O(1/k)$ by the telescope after SixGrid (20). Equivalently one sums the cumulative tails from each side, using $O(1/N)$ anchor errors. At bounded offsets use the profiles in SixGrid §6. Up to $o(1)$ in the force sum just one outside mass and its reflection may each move by at most the fraction $1-1/\sqrt2$ of a one-step transfer. A complete one-step transfer of those two masses has, after the score normalization and multiplication by $k$, absolute value $|H'(q/k)|/3+o(1)$ by the same force computation as in (2). This proves (4). All estimates hold on arbitrary subsequences as stated, with no assumption that a maximizing configuration is symmetric.

## 2. The running maximum and the missing score values

Choose $s_0$ as required by SixGrid, above $H(0)$ and strictly below $S_{\max}$. There is a fixed interval $[b_-,b_+]$ with $b_->0$ on which $M_0=H>s_0$ and $H'$ is strictly positive, with the same properties on a larger open interval. Indeed $\sup H=S_{\max}$ by density of the irrational line. On a compact interval reaching a value above $s_0$, choose an intermediate value above $s_0$ avoiding all wall values and all critical values of $H$ off walls. This is possible by the one-dimensional critical value theorem on the smooth pieces, or by covering the sets $|H'|<\epsilon$ there by their component intervals and summing image lengths. At the first hit the derivative is positive. Move a little to the right and take a compact subinterval. On this subinterval the running maximum is attained uniquely at $b$.

Define a unit-square spacing $t_k(b)$ by
$$
                  3\Gamma(t_k(b))=D_0-2G b k/N .
$$
This is decreasing in $b$ and its image interval has length $\Theta(k^{-8})$ by the definition of $\Gamma$. It lies in $(0,T_n)$ by the strict limiting parameter margin in CycleCounts and CycleGrids Theorem 1. We claim, uniformly on $[b_-,b_+]$,
$$
   F_n(t_k(b))-S(X)=\max_{0\le q\le b k,\ q\in\mathbb Z}G_k(q)+O(1/k)
                       \ \longrightarrow\ H(b).                 \tag{5}
$$
The convergence on the right follows by (2). The maximizing integer on the right stays at $q/k$ bounded away from zero. Decrease it by boundedly many steps so that $q\le b k-C'$ for a sufficiently large fixed $C'$ and the phase requirement of SixGrid Proposition 2 holds. Equations (2)–(3) and that construction prove the lower bound. Thus all actual optimizers in the window have gain above $s_0$. Apply SixGrid Proposition 1 to their actual separation, which is at least the required one. It gives $q\le bk+O(1)$. Equations (2)–(3) now give the matching upper bound, proving (5). Every jump inside this interval has size at most $C/k$ by (2) and (5), taking limits also from the open side.

Put $V=H(b_+)-H(b_-)>0$. We bound the Lebesgue measure of the range of the left side of (5) by
$$
             \limsup_{k\to\infty}|\operatorname{range}|
                          \le \frac{2(1-1/\sqrt2)}{3}V .          \tag{6}
$$
In fact any optimizing integer from the upper bound has $q/k=b+o(1)$ by uniqueness of the running maximum and compactness, using (2), (3), (5). There are $O(k)$ possible integers. For those with conjugate phase within fixed distance $\epsilon$ of the finite exceptional set use (3). Their number is $O(\epsilon k)+o(k)$ by the irrational rotation in Proposition 2 on each layer, so the total length used is $O(\epsilon)+o(1)$. On the complementary compact set use (4), uniformly by the subsequence criterion. For each $q$ a single interval centered at $G_k(q)$ of radius
$$
                 \frac{1-1/\sqrt2}{3k}H'(q/k)+o(1/k)
$$
suffices, using the larger open interval for the endpoints. Sum the lengths, extend to the whole list from $k(b_--o(1))$ to $k(b_++o(1))$, and use the Riemann integral of $H'$. Send $\epsilon$ to zero. This proves (6). The possible fractional split is the reason for retaining a nonzero term in this bound.

For a monotone function the loss between endpoint values apart from its jump sizes equals the measure of its range. This follows by removing the gaps of the jumps, ignoring their countably many endpoints. Here compactness gives left continuity in spacing, so the jumps in the open interval are precisely genuine right drops. The two endpoints, considered from within the window, cost $O(1/k)$ by (5). We have proved
$$
  \liminf \sum_{t_k(b_+)<t<t_k(b_-)}
       [F_n(t)-F_n(t+)]\ge \left(1-\frac{2(1-1/\sqrt2)}3\right)V>0.
                                                                    \tag{7}
$$
In particular more than four fifths of this limiting loss is carried by jumps. To get (1), one can use the same covering intervals as in (6) with a sufficiently small fixed exceptional radius and a fixed small enlargement of the other radii in units $1/k$. There are $O(k)$ such intervals and their total length is bounded away from $V$. The complement in the score span between the endpoint values has $O(k)$ components of total length bounded below. Discard components of length at most $\epsilon'/k$ with $\epsilon'$ sufficiently small, keeping a fixed positive total length. The remaining open components are covered by jump gaps up to endpoints. Each such gap is of length $O(1/k)$ by (5). Hence at least a constant times $k$ different gaps of length at least $\epsilon'/k$ are required. Since $n\sim\alpha k^2$, this proves (1). $\square$

The result concerns the whole integer exponent sequence. Its consequence for the distribution of populations is given in [FiveOrbits](FiveOrbits.md).

# A square-root jump count with a forced corner

**Theorem.** Let $s=\sqrt3$ and
$$
        M+sk=5(1+s)(2+s)^j,\qquad n=(M+1)(k+1)/2 .
$$
There is an absolute constant $c>0$ such that, for every sufficiently large integer $j$, at least $c\sqrt n$ distinct spacings in $(0,T_n)$ satisfy
$$
                      F_n(t)-F_n(t+)>c/\sqrt n.                   \tag{1}
$$
In a certain interval of width $\Theta(k^{-8})$ the total loss tends to a positive constant, the sum of all jump sizes has the same limit, and the continuous loss is $O((\log k)/k)$. The largest jump there has order $1/k$.

This is a third orbit with a square-root count. It differs from the two earlier cases in requiring a corner site in every high limiting profile. We prove the score and jump assertions below, using [FiveGrid](FiveGrid.md), [FiveTests](FiveTests.md) and [FiveBuild](FiveBuild.md) for the separation estimates. [SixOrbits](SixOrbits.md) gives the population consequences.

## 1. A force estimate on each layer

Use FiveGrid throughout, including the median choice. Define $G_k(q)$ by the linear score of the following reference. Use the masses of FiveGrid (5) with $(l,h)=(0,0)$, so the two moving masses before reflection are $A$ at $c-P,c+Q$ and the fixed corner mass is split equally over $-P,0$. Define $\widetilde G_k(q)$ by the same rule with the fractions prescribed there when the conjugate layer is 4 or 1. This uses only $q$ and the grid, not the optimizer. More precisely with the odd signed primitive $f^0$ of each such list the score expression is
$$
                     \frac{nB}{4\ell}\sum_I\Psi_I f_I^0
$$
with $\Psi_I$ as in [SixSites §1](SixSites.md) on the five layers. It includes the doubled tangential forces at the walls. These are expressions for gains above $S(X)$, and a reference for a score comparison need not be feasible at the tested separation.

Set
$$
 H(b)=-c_{50}A_*\big(4\Phi(b/s,b)+\Phi(0,0)\big),\qquad
                     M_0(b)=\max_{0\le x\le b}H(x).
$$
Uniformly for $0\le q\le Ck$ with any fixed $C$,
$$
 \begin{split}
     G_k(q)&=H(q/k)+o(1),\qquad |G_k(q+1)-G_k(q)|=O(1/k),\\
     k(G_k(q+1)-G_k(q))&=H'(q/k)+o(1)
                       \quad\text{on compact intervals off walls}.
 \end{split}                                                       \tag{2}
$$
These follow by the proof of SixSites (2). Indeed the signed reference near zero is still bounded with bounded variation on each layer. The four moving positions agree up to opposite signs and $O(1/k)$ errors with the negative ray $(-q/M,-q/k)$ on the reflected torus. The fixed position gives the constant $\Phi(0,0)$ term by CornerScale (8). Increasing $q$ by one moves the first two masses earlier by one step and the two reflected masses later. The primitive changes just at those four steps by the signed interval rule. The limit of the scaled first difference off walls is $-4c_{50}A_*\psi(b/s,b)/(s/2)$ in the notation of SixSites §1, which equals $H'(b)$ by [InfiniteJumps (7)](../square/InfiniteJumps.md). The same finite-step comparison gives $\widetilde G_k(q)-G_k(q)=O(1/k)$ wherever both are defined.

We use the quantitative estimate
$$
             \left|\sum_{I\in\mathcal A}\Psi_I\right|
                          \le C k\log(2k)                          \tag{3}
$$
for every segment $\mathcal A$ of a layer with at most $N$ indices. In physical coordinates the $P$ step adds $(1,1)$ modulo $(2M,2k)$. Split by the $2k$ vertical residues. On each row, as a function of continuous horizontal coordinate modulo two, the reflected force sampled by $\Psi$ has a bounded variation extension uniformly in the row and grid. Use the average of unit directions defining the force on $[0,1]$. Each summand has bounded variation since the direction along a straight line traces at most a semicircle, or has a single jump through zero. The endpoint changes, reflections and tangent factors cost a bounded amount. Use the extension with opposite vertical residues reflected consistently. The horizontal integrals of the row functions sum to zero over the $2k$ rows by reflection, including the wall rows whose normal components vanish. Along a row the step in half-period units normalized to a circle of length one is $k/M=1/s+O(k^{-2})$. Over $O(k)$ visits the error from the row integral times the number of visits is $O(\log(2k))$ by the quadratic rotation estimate of MovingPeak §2. The visit counts differ by at most one. This proves (3).

## 2. All optimizing scores lie in short intervals

The gain in the construction of FiveBuild is $G_k(q)+O(1/k)$. Indeed the reference has only bounded mass shifts, and the primitive correction is $O(1/N)$ in supremum. For all competitors under FiveGrid (1) the gain is also
$$
                         S-S(X)=G_k(q)+O(1/k).                    \tag{4}
$$
The absolute sum of the difference of primitives is bounded by FiveGrid (7) and the bounded changes of reference. The Taylor error in the score is $O(k^{-2})$ as in InfiniteJumps §2. For the wall normals even the bound $O(B)$ on total retreat in enlarged coordinates gives $O(1/k)$ in the score, by the restored diagonal excesses in FiveGrid (6).

For actual optimizers satisfying also FiveGrid (4) there is the sharper conclusion
$$
                         S-S(X)=\widetilde G_k(q)
                                      +O((\log k)/k^2).            \tag{5}
$$
We check the two issues in this assertion.

**Wall normals.** The corner at the fixed site is exactly at its original position for any optimizer here. After the chosen symmetry it is at the origin in the reference grid. The only potentially tight incident pairs are the diagonal directed into the square and the first horizontal pair. At the diagonal, moving the point back to the origin increases the length whenever a normal retreat was positive, since both components to the neighbor are bounded below. At the horizontal pair the restored horizontal component alone is $u+(B/v)Y_0$ because $\mathcal I0=0$. By the singleton comparison in FiveGrid §3 we have $H_0=A/2+O(\rho_*)$ and $x_Q=O(\rho_*)$ (the latter index is far from the moving center by $q-1$ steps). Thus $Y_0$ is bounded below by a positive constant. The other endpoint is a bottom wall point with unchanged horizontal coordinate on restoration. Moving just the corner back places its horizontal distance above the required separation, since $\ell\sigma=u+O(B/N^2)$. All other pairs with that corner have a fixed margin. The change strictly improves the score for a nonzero retreat. For instance the average unit directions of the other points from the corner have both components bounded below throughout the move by convergence to the uniform square and the vanishing displacements. This proves the claim without assuming each individual distance increases.

At other walls use the diagonal estimate of SixSites §1.1. The starting index of every reflected diagonal incident to a wall, other than the considered corner diagonals, is at least a constant times $k$ steps from all mass centers in its layer. The moving centers avoid walls and within this distance of the fixed center only starts $0,-P$ on that layer can meet a wall. They give exactly those corner diagonals. Thus the total absolute mass on the starts under consideration is $O(1/k)$ by the first moment. The summed penalty terms give $O(1/N)$ after division by $N$ in FiveGrid (6). The restored squared excess dominates a fixed multiple of each normal retreat, proving total retreat $O(B/k)$ and score error $O(k^{-2})$.

**Primitive error.** Compare to the signed primitive giving $\widetilde G_k(q)$. At the fixed bounded offsets through radius $R_0+3$ of FiveGrid §4 the absolute sum of the errors is $O((\log k)/k)$, using the mass errors in §5 there, the anchor bounds of (7) and $\rho_0=O((\log N)/N)$. In particular no estimate uniform in a nonvanishing conjugate coefficient was assumed at the fixed corner. Between there and $\alpha_0 k$ the absolute sum is $O(1/k)$ by the telescope following (18) in FiveGrid. Changing reference by the finitely many transfers in (5) of that note adds only bounded strings at the centers, with at most $O(1/N)$ common constant for the mean adjustment. On the exterior the difference has supremum and variation $O(1/N)$ by (7), (18) there. By (3) and partial summation the exterior costs $O((\log k)/k)$ in the unscaled force sum. Multiplying by $nB/(4\ell)=O(1/k)$ proves (5).

## 3. Counting distinct gaps in the range

Choose a compact interval $[b_-,b_+]$ with $b_->0$ on which $M_0=H>s_0$ and $H'>0$, with the same properties on a larger open interval avoiding walls. Require the running maximum to be attained uniquely there at the right endpoint of $[0,b]$. This is possible exactly as in SixSites §2 since $H(0)<s_0$ and $\sup H=S_{\max}$ by the dense ray. Take a regular value between $s_0$ and a larger attained value, avoiding wall values on the compact ray segment in use, and use the first crossing. Define unit-square spacings $\sigma_k(b)$ by
$$
                 5\Gamma(\sigma_k(b))=D_0-2Gp^2 b k/N .
$$
This gives a decreasing window of width $\Theta(k^{-8})$. It lies strictly inside $(0,T_n)$ since the limiting level is strictly below the packing endpoint in CycleCounts and CycleGrids.

For all $b$ in the compact interval,
$$
       F_n(\sigma_k(b))-S(X)=G_k(\lfloor bk\rfloor)+O(1/k)
                                  \ \longrightarrow\ H(b) .       \tag{6}
$$
For the lower bound take an integer $q\le bk-C'$ within a bounded number of steps with the phase required by FiveBuild. A sufficiently large fixed $C'$ absorbs the spacing error there. Equations (2) and (4) give the bound. In particular all actual optimizers meet the score threshold. By FiveGrid (3), applied at their actual spacings, their integers satisfy $q\le bk+O(1)$. By (2) and (4) and the unique running maximum we have $q/k=b+o(1)$ uniformly. On the larger open interval the scaled first differences are bounded below by a fixed positive constant. Consequently $q\ge bk-O(1)$ by the lower bound. This proves (6) and also gives the lower bound (4) of FiveGrid for the actual spacing with a fixed constant.

By (5) every optimizing score in the window now lies in one of $O(k)$ intervals of length at most $C(\log k)/k^2$. The location of each interval depends only on the corresponding integer and grid. Their total length is $O((\log k)/k)$. For a monotone function the measure of its range is the total loss less the sum of the gaps at its jumps, ignoring endpoints. Here compactness gives left continuity in spacing, so these gaps count exactly the genuine right drops. Thus the continuous loss has the asserted bound. The limiting total loss is $V=H(b_+)-H(b_-)>0$. Every individual jump inside the window is $O(1/k)$ by (2) and (6) including one-sided limits. Endpoints cost at most this much when counted from within.

Finally the complement of the covering intervals in the score span has $O(k)$ components of total length tending to $V$. Discard components of length at most $\epsilon'/k$ with $\epsilon'>0$ sufficiently small to retain positive total length. Each remaining component belongs to a jump gap up to endpoints. Since no single gap has length more than $C/k$, at least a constant times $k$ different jump gaps have size above $\epsilon'/k$, apart from at most two endpoint losses. This proves (1) since $n\sim (s/2)k^2$. $\square$

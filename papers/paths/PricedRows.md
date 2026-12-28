# The finite core and its first score moment

We combine [GridPressure](GridPressure.md) and [FiniteRecovery](FiniteRecovery.md). The main step is to choose the clipping level from an order statistic of the actual primitive error. A fixed offset range then suffices on both sides of the score comparison. The discarded rows may be arbitrarily numerous on the finite grid.

## 1. Quantities and statement

Use a fixed ordinary even primitive seed $(b,h)$ with $4\mid h$, $h>4$, the units $D_*=D_{\rm reg}(S^*)>0$, $t(d)$ and $\mathcal L_k$ of [WallSampling](WallSampling.md), and
$$
            \epsilon_k=\sqrt{\log k/k},\qquad \omega_k=\log k/k .
$$
Choose $c>0$ small enough for SecondSeparation and fix $0<\eta<c$. Consider **every** internal spacing $t\ge t^0$ at which the optimal normalized loss belongs to
$$
                          [\eta/\log k,c/\log k] .                 \tag{1}
$$
We allow both the closed optimum and the strict trace here. In the latter case take strictly feasible packings approaching that trace to within $\omega_k$ in loss units. The same tolerance is allowed above the closed optimum loss. The constants $c$ and $\eta$ can be taken with room to double the upper bound and halve the lower bound when passing to approximations.

For the price reference take any one fixed optimizer at $t^0$ on each grid. Let $p^\circ_k$ be the sum over its first-half sites of the averages of $p_j=(P_j-\min P)/c_1$ against the normalized positive cluster masses in the respective arcs. For actual centers $C_i$ of a competitor let $u_i(j)$ be the cumulative law of offsets on a finite list as in GridPressure, and put
$$
 \begin{split}
    m_i(u)&=\sum_j j\,(u_i(j+1)-u_i(j)),\qquad
          \Psi_I=P_I-P_{I-1},\\
    B_k(C,u)&=\sum_{i<h/2}
             \left(p_{C_i}+\frac{\Psi_{C_i}}{c_1}m_i(u)\right)-p^\circ_k .
 \end{split}                                                       \tag{2}
$$
The letter $m_i(u)$ here is a mean offset, not an index. The table $D_k(u)$ uses both halves including the reflected rows.

**Theorem 1.** Under (1) the spacing satisfies
$$
                 \left|\Gamma(t)/(Ge)-D_*\right|=O_\eta(\epsilon_k).
                                                                    \tag{3}
$$
After the chain extraction of GridPressure there are a fixed $R$ and laws on $[-R,R]$ at those very centers such that
$$
 \begin{split}
 \Gamma(\delta(Y))/(Ge)&\le D_k(u)+O(\omega_k),\\
                \mathcal L_k(Y)&=B_k(C,u)+O(\omega_k) .             \tag{4}
 \end{split}
$$
Here $Y$ is the original optimizer or approximate optimizer being tested. Conversely the same table produces a packing at separation strictly greater than $t(D_k(u)-C'/N)$ with loss $B_k(C,u)+O(1/k)$. This converse applies also to other laws on those same centers satisfying the comparisons of GridPressure with pressure bounded below by a positive constant.

For $b_I=f_I-f_I^0$ of PressureRecovery, the **original** packings in this statement satisfy
$$
   \sum_{d(I)>R} (|b_I|-K_0\log k/N)_+=O_\eta(\epsilon_k)          \tag{5}
$$
for suitable fixed constants. Each fixed center tuple accounts for an interval of length $O(1/\sqrt{k\log k})$ in loss units. If its mean-offset prices are also fixed to precision $O(\omega_k)$ the remaining length is only $O(\omega_k)$, or $O(\log k/k^2)$ in the original distance sum.

The statements using extraction mean that from any sequence one can extract a subsequence with fixed constants and partition. The constants in (3) and the asserted interval lengths can be taken uniformly at the fixed seed and margins. We give details of uniformity below.

## 2. The lower comparison approaching the best regular pressure

We first construct packings with
$$
       \Gamma(\delta(Y))/(Ge)\ge D_*-C_\eta\epsilon_k,\qquad
                          \mathcal L_k(Y)<\eta/(2\log k).          \tag{6}
$$
By FiniteProfiles Theorem 2, take a finite list at a vertex of an angular region giving $D_*$ from the specified side, together with its partition and fixed cumulative laws. We can take the region to have interior in the independent angles. Indeed a tuple with regular angles has no noncompulsory time equality of rows or meeting of a row and an endpoint. It can be approached from an open region preserving these strict signs, with the same limiting signed integral. The supremum over the finitely many such closures therefore suffices. For this fixed list move from its vertex toward one fixed interior point by a factor $C_2\epsilon_k$. In all the finite order comparisons with a nonconstant affine left side this gives margins at least $c_2 C_2\epsilon_k$ for large grids. One may include the adjacent rows and all the time comparisons with endpoints in the construction by further subdivision. Equalities within a chain stay exact. On the given side the pressure changes by $O(C_2\epsilon_k)$ by the affine length formula of OrderedPressure §1.

Use the copied cheap sources within the two blocks as in WallSampling §1. Their sum of prices exceeds the reference by at most $O(\epsilon_k)$, and their diagonal increments $\Psi$ are $O(1/k)$ before moving to the desired angles. Their site parameters agree with $S^*$ up to $O(\epsilon_k)$. After arranging exact step $T$ in each chain choose shifts of the chains in disjoint decreasing blocks of length
$$
                              L=\lfloor\lambda_0/\epsilon_k\rfloor
$$
with equally large gaps, using at most $C_h L$ shifts in absolute value. Here $\lambda_0>0$ is a sufficiently small fixed constant. In any such block the angles with step $T/N$ come within $O(1/L)$ of any target, by using a denominator of $z$ comparable to $L$ and at most $L$, since $z$ has bounded partial quotients. The target angles are those selected above. Take $C_2$ sufficiently large depending on $\lambda_0$ and the fixed lists so that the errors of $O(\epsilon_k/\lambda_0)$ and $O(\epsilon_k)$ do not spoil any of the required margins. This works on the reflected half too. The site locations change by $O(L/N)$ in this last step. The resulting row comparisons hold. The table value changes by $O_\eta(\epsilon_k)$ by the finite cut formula. In that formula changes in the pure endpoint events $S_i,S_i-a$ cost at most this amount, even if some equalities between endpoints separate, since they affect only a set of this length in the integration variable.

These grid centers and angles have the separations needed for GridPressure Theorem 2 by the chosen margins. Hence they realize the first inequality of (6) after increasing its constant. By the interior increment bound in PhysicalPrices the cost in price units for the shifts is at most $C_h'(L+L^2)/k$, the constant here allowed to depend on the seed. The bounded offsets and the construction error cost $O(k^{-1/2})$ or less, by FiniteRecovery (15) and the total mass error in GridPressure. The score formula of PressureRecovery §4, subtracting the same reference at $t^0$ as in (2), has error $O(1/k)$ in these units as verified in §4 below. Choose $\lambda_0$ small enough that $C_h'\lambda_0^2<\eta/4$. This proves (6), since $\epsilon_k=o(1/\log k)$. In particular (6) proves the lower bound in (3) for closed optima and strict traces.

## 3. An adaptive clipping level

Take the sequence at (1) and the extractions as in WallSampling. By (6), increasing separation from $t$ to the actual $\delta(Y)$ can only leave the pressure limit equal to $D_*$, by WallSampling Theorem 1. Thus the finite support conclusion of §5 there applies. In particular **outside some fixed number of indices** the maximum of $|b_I|$ tends to zero. Indeed the finitely supported limiting cumulative distributions give this statement at any fixed offsets after accounting for the bounded reference shifts, and the pointwise moment estimate $|b_I|\le C/(1+d(I))$ gives it uniformly at growing offsets.

Take the constants of FiniteRecovery Proposition 2 after extraction, enlarging $C_1$ if needed for the threshold and $C_0$ for the column tilts in its proof. Let
$$
      r_I=(|b_I|-C_1\log k/N)_+ .
$$
Choose an integer $A_0>4C_1+10$ also larger than the fixed number of exceptional indices above. Let $\rho$ be the $(A_0+1)$st largest of the $r_I$, and put
$$
            \tau=\max(C_0/k,4\rho),\qquad
                       R_\tau=\sum_I\min(\tau,r_I).
$$
We have $\tau=o(1)$. The order statistic gives the following alternatives.

* If $R_\tau<C_1\tau$, necessarily $\tau=C_0/k$ since otherwise the first $A_0$ entries alone would contradict this inequality. There are at most $C_1$ entries bigger than $\tau$, and after them the remaining sum is $O(1/k)$. All entries bigger than $\tau$ are at bounded distances from the centers. To see the last assertion, use the cumulative tail formula FiniteRecovery (5), monotone on each side inside an arc up to $O(1/N)$ errors. An entry bigger than $\tau$ forces $r\ge\tau/2$ on the segment back to the center, apart from the center step itself, so its length is at most $2C_1+O(1)$. Consequently (1) of GridPressure holds for the original packing.
* If $R_\tau\ge C_1\tau$, use FiniteRecovery Proposition 2 and its formula (7). The trimmed core has **fixed radius**. On either side a nonzero cumulative tail of the core requires the original absolute primitive difference to be at least $3\tau/4-O(1/N)$ there, since the tilt is at most $\tau/4$. Thus $r_I>\tau/2\ge2\rho$ at every such offset. There are at most $A_0$ of these, and the surviving tails in each arc are consecutive on each side of the center. Hence the radius is at most $A_0+2$. The new packing $\widetilde Y$ satisfies
$$
           \Gamma(\delta(\widetilde Y))\ge
                    \Gamma(\delta(Y))+c_3 R_\tau .                \tag{7}
$$
Its additional masses have total absolute value $O(\log k/N)$, so its primitive relative to the trimmed core is bounded by $O(\log k/N)$ by oddness. It satisfies (1) of GridPressure after increasing $K_0$ there. Use the **original** adjusted centers in that theorem. They are within bounded shifts of the new medians and retain the separations and the chain partition. The estimates of PressureRecovery hold directly from the construction, or by the bounded score comparison in §4 below, and its wall retreats are zero.

Denote by $Y'$ the original packing in the first case and the new one in the second. Apply GridPressure Theorem 1 to $Y'$ and use (7) if applicable. This proves the upper bound in (3) and the first bound in (4), and gives $R_\tau=O_\eta(\epsilon_k)$ in either case by (6). In the second case $\tau=O_\eta(\epsilon_k)$ as well. Outside a fixed radius the sum of $r_I$ is $O_\eta(\epsilon_k)$: indeed $r_I>\tau$ implies a bounded distance from the centers even in the second case, because then the segment back to the center has $r>\tau/2>\rho$ by the same monotonicity. Thus (5) holds. The cumulative laws provided by GridPressure agree at any fixed offsets with the original ones to $O_\eta(\epsilon_k)$, except at clamped tails where the same bound holds for the error on taking a sufficiently large fixed radius. This uses the clipping formula and the mass errors in the second case.

## 4. Recovering the mean offset in the score

For a packing with the stated mass and wall bounds let $p_k^{\rm av}$ be defined as $p_k^\circ$ but at this packing. The physical score formula gives
$$
  \mathcal L_k=(1+O(1/k))(p_k^{\rm av}-p_k^\circ)+O(1/k).           \tag{8}
$$
In fact in PressureRecovery §4 the wall and Taylor errors are $O(k^{-2})$ before scaling. The total negative mass and the normalization changes of the positive masses cost $O(k/N)$ in primitive units. Reflection uses $P_{-1-I}=P_I$, and the common $\min P$ cancels. The remaining multiplier is
$$
              \frac{32k}{D A_*}\frac{nB}{4\ell}\,2A=1+O(1/k).
$$
The average prices are bounded by the price bounds at the medians and the bounded first moments, since the single increments are bounded. This computation also applies directly for the construction of FiniteRecovery §4 using its $O(\log k/N)$ change from a fixed-radius core and zero normal retreats. In fact its positive averages, if needed, may equivalently be replaced by those of the fixed-radius core at a cost $O(\omega_k)$ using $\|P\|_\infty=O(k)$. Thus it has bounded loss before applying the remaining assertions of PressureRecovery.

At each actual center in §3, SecondSeparation (8) and its bounded-shift estimate give
$$
                       |\Psi_{C_i}|=O(1/\sqrt{k\log k}).
$$
At bounded offsets one has $P_{C_i+j}=P_{C_i}+j\Psi_{C_i}+O(1/k)$ by the interior difference bound. We first claim that
$$
                          \mathcal L_k(Y')=B_k(C,u)+O(\omega_k).   \tag{9}
$$
In the second case of §3 use the trimmed finite laws, changing them to the table laws at a price of $O(1/k)$ or less by the bounded radius and GridPressure §2. The remaining masses cost $O(\omega_k)$ as above. In the first case of §3 use (1) of GridPressure. A positive mass beyond the clamping radius $R$ costs at most a constant times $\min((|j|-R)_+,k)$ per unit mass on clamping. Indeed apply the increment bound and the bound on $\|P\|_\infty$ at the two ends. Sum its cumulative tails from the first offset beyond the clamp to distance $R+k+2$ on the same side, as in FiniteRecovery §5. The sum over the fixed arcs is at most
$$
           O(1/k)+O(k\log k/N)=O(\omega_k)
$$
by the cumulative formula, (1) of GridPressure and a sufficiently large $R$. This proves (9). The actual packing in the converse in Theorem 1 has total absolute mass error $O(1/N)$, and so the same calculation gives $O(1/k)$ there.

In the second case of §3 the original packing still needs a **lower** cost bound. In the range $|j|\le c_4 k$, for small fixed $c_4>0$, use
$$
              P_{C_i+j}\ge P_{C_i}+j\Psi_{C_i}-O(|j|/k).
$$
Indeed $\psi$ is increasing along the diagonal in the interior, with a uniform positive lower derivative near the physical minima, and $\Psi$ differs from $\psi$ by $O(1/k)$ there. The $O(1/k^2)$ change of the aspect ratio does not affect this assertion. Sum the increments forward or backward. At greater distances use $P_{C_i+j}\ge P_{C_i}-O(1)$, with total mass there $O(1/k)$. In the linear term up to distance $c_4 k$, clamping at $R$ changes the truncated first moment by $O_\eta(\epsilon_k)$: sum the cumulative tails as in (9) using (5), and use the $O(1/k)$ mass bound for the omitted far offsets when evaluating the clamped law. The change to the finite laws of $Y'$ also costs $O_\eta(\epsilon_k)$ in the clamped first moment by §3. Multiplying by the bound for $\Psi$ costs $O_\eta(1/k)$. The $O(|j|/k)$ errors sum to $O(1/k)$ by the original first moment bound. We have proved
$$
                         \mathcal L_k(Y)\ge B_k(C,u)-O_\eta(1/k)
$$
in that case. Conversely (7) gives a feasible competitor in the same problem, including for a strict trace. Near optimality and (9) give $\mathcal L_k(Y)\le B_k(C,u)+O(\omega_k)$. This finishes (4).

For clarity about uniformity, any failure of the bound (3) would give a sequence with its ratio to $\epsilon_k$ tending to infinity, contradicting the extracted result. The same diagonal argument allows uniform finite choices of the bounds on the adjustment, radius and errors in the existence of (4)–(5). In detail, allow bounds up to an integer $m$ on these quantities and on the constants in the conclusion, allowing any partition obeying the table conditions. For any required fixed minimum break margin in integer steps include that requirement as well. If no $m$ suffices on all sufficiently large grids, choose successively larger grids failing for $m\to\infty$. The extracted construction has fixed bounds and divergent margins at the breaks, contradicting the choices on its subsequence. Likewise, for two attained values using the same medians, (2)–(4) and the $\Psi$ bound give a uniform interval length $O(1/\sqrt{k\log k})$, since each allowed bounded center adjustment costs at most this much. This argument applies also to medians differing by any fixed bounded number of steps. $\square$

## 5. Consequences and remaining scales

Suppose the optimal value passes continuously through (1). Its pressure range in (3) has width $O_\eta(\sqrt{\log k/k})$, hence width $O_\eta(k^{-15/2}\sqrt{\log k})$ in separation by ThinPressure (1). On that range it needs at least a constant times $\sqrt{k/\log k}$ different median tuples, even grouped into fixed-radius neighborhoods. Counting the finer prices (2) in intervals of width $\omega_k$, it needs at least a constant times $k/\log^2 k$ such intervals. These assertions follow by covering the interval of length $(c-\eta)/\log k$ in normalized loss, or any fixed positive proportion thereof. They do not assume continuity of the maximizing configurations themselves.

The pressure supremum used in (3) is a finite optimization, but its angular maximizing sets may contain faces. Nor does (4) discretize the mean offsets of the contributing rows. A bound for the number or the total span of the prices near the upper pressure envelope is still required for a jump conclusion.

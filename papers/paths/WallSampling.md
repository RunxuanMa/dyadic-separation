# Sampling the walls between coincident limiting rows

We combine the two physical separation estimates with the ordered signed test. For the cheapest list the conclusion includes **all** competitors with loss at most $c/\log k$, even when different chains have the same limiting orbit of the second phase. At this scale the order of the nearly coincident rows has to be read on the actual grid before taking a limit.

## 1. A threshold for all competitors at small loss

Fix an ordinary even primitive orbit with $4\mid h$, $h>4$. Use $\mathcal L_k,\epsilon_k=\sqrt{\log k/k}$ and the list of [SecondSeparation](SecondSeparation.md). Denote this list with its reflected half by $S^*$, and set
$$
                        D_* = D_{\rm reg}(S^*)
$$
as in [ImplementRows](ImplementRows.md). This is a positive real algebraic number by §5 there and [FiniteProfiles](FiniteProfiles.md). Recall that $\Gamma(t(d))/(Ge)=d$ and that the normalization of the score is
$$
        \mathcal L_k(Y)=\frac{32k}{D A_*c_1}
                                 (F_n(t^0)-S(Y))
$$
where the unsubscripted $D$ here is the norm $3k^2-M^2$.

**Theorem 1.** For some $c>0$ depending only on the seed,
$$
 \lim_{k\to\infty}\ \max\left\{\frac{\Gamma(\delta(Y))}{Ge}:
        \delta(Y)\ge t^0,\quad \mathcal L_k(Y)\le c/\log k\right\}
                           = D_* .                                \tag{1}
$$
Moreover for each fixed $0<d<D_*$ there are strictly feasible packings at $t(d)$ with $\mathcal L_k=O_d(\epsilon_k)$.

In particular, all spacings $t\ge t^0$ with optimal loss in $[\eta/\log k,c/\log k]$, for any fixed $0<\eta<c$, satisfy
$$
                         \Gamma(t)/(Ge)=D_*+o(1).                 \tag{2}
$$
This includes strict traces on decreasing $c$ if necessary. Either the optimal value skips levels in this interval or it has to pass through them at this same limiting pressure. No assertion of a positive jump follows just from (2).

For the lower bound take finite regular data with pressure strictly greater than $d$. In the construction of ImplementRows §2 start from the independent position minima, sort and copy within the two blocks using (7) of SecondSeparation and its proof. The cost of sorting and copying is $O(\epsilon_k)$. To justify copying, the coordinates converge to the prescribed list, and indeed are within $O(\epsilon_k)$ by DigitPrices Theorem 2 on the sorted entire-atom placement. Sorting costs at most $O(\epsilon_k)$ by the finite transport formula. Copying a cheapest source with the position constants subtracted then costs at most $O(\epsilon_k)$ as well. The additional shifts of size $O(k^{1/4})$ cost $O(k^{-1/2})$ at these sources. In fact at a position minimum $|\Psi_m|=O(1/k)$ by using both diagonal neighbors, and a fixed number of $Z$ and diagonal shifts changes $\Psi$ by $O(1/k)$ by the interior estimates of PhysicalPrices. Summing the diagonal increments proves the claim. The fixed profiles and bounded-variation corrections in that construction have additional cost $O(k^{-1/2})$ or smaller by (15)–(16) of FiniteRecovery and the direct Taylor estimate for the constructed arrays. This proves the strict lower comparison. Given the upper bound, (2) follows by monotonicity and $\epsilon_k=o(1/\log k)$.

## 2. A broader upper bound

The argument for the upper bound works at any bounded loss, with the following separation hypothesis. Use all chains and adjusted centers of [PressureRecovery §2](PressureRecovery.md), passing to limiting coordinates $S$. For any two different chains with first centers $C,C'$ require for every fixed $a,b\in\mathbb Z$ that eventually
$$
                  \operatorname{dist}_N(TC+a+bT,TC')>3k .        \tag{3}
$$
Write $\gamma=\lim\Gamma(\delta(Y))$. We will show
$$
                         \gamma/(Ge)\le D_{\rm reg}(S).           \tag{4}
$$
Condition (3) is automatic under the hypotheses of (1) by SecondSeparation, and $S=S^*$ by DigitPrices. In (4) one cannot simply exchange the infimum over tests with a limit allowing coincident times.

We recall the input from PressureRecovery §§2–3. Use $B_I=N(f_I-f^0_I)$, where $f^0$ places all masses at the adjusted centers. On compact subintervals of the limiting gaps $B_I$ is uniformly bounded with bounded variation. The step functions in the variable $I/N$ have a local $L^1$ limit $b$, integrable over the circle, with $V=b(\cdot+z)-b\ge0$ a.e. on low. Take
$$
   L=G\int_{\rm low} V,\qquad \beta=\mathcal Q\gamma+L+\sigma,
                     \qquad \sigma\ge0
$$
as in PressureRecovery (7)–(8). By extraction we can assume all these limits exist. Fix $\nu>0$. For a sufficiently large fixed $R$ use the short rows $-R<j\le R$ in every chain with the limiting cumulative fractions. On **every** lifted interval of steps avoiding resets at the centers we have
$$
 B_d-B_c\ge \beta(d-c)/N+
          \sum_{\substack{c\le I<d\\I\ {\rm in\ retained\ groups}}}
                       a_I-\nu-o(1).                              \tag{5}
$$
A group consists of the consecutive indices $TC+jT+i$, $-1\le i<m$, of ImplementRows (5), with $m$ the number of columns. Its individual $a_I$ are the limits of $\theta'_k\mathcal G(H_{TI})$ on that row, summing to $-\mathcal Q f_j$. Formula (5) follows by summing the diagonal inequality off centers and using the uniform interval comparison of PressureRecovery (7). The omitted cut rows beyond $R$ cost at most $\nu$ in absolute sum by the summable tails and the slowly increasing cutoff in that comparison. Division by $d_I=1+O(1/N)$ costs $O(1/N)$ in total. Only bounded offsets, fixed before the grid limit, are used in (3).

## 3. Separating ties on the actual grid

Take for the initial angles of the retained chains $TC/N$ modulo one, perturbed by $O_R(1/N)$ to make the data regular. Use $\hat y$ for these angles. For a reflected chain take the exact reflected angle $-z-\hat y$ of its partner, which differs from its own $TC/N$ by $O_h(1/N)$ modulo one. The site data $S$ for the pressure computation remain fixed at their limits. As in ImplementRows §4, along any run hitting sites in the limit adjust the entries **only** in those site rows as necessary, so that (1) of that note holds at the perturbed angles. Use a fixed truncation containing any such runs, or enlarge it to contain them before perturbing. This works independently on each chain and its reflection. Indeed the at-most-one missed comparison uses PhysicalPrices (1) for the conjugates relative to the sites, with no hypothesis on other conjugate orbits. Away from such runs the open low comparisons persist. This gives regular data $\hat u$ agreeing with the original entries on all retained non-site rows and with zero and one tails. The test coefficients at the changed rows are $o(1)$ uniformly over (3) of OrderedPressure by the end bounds in ImplementRows §4.

Consider all retained rows **off** limiting sites, including rows of weight zero. In gap $i$ use the time $\tau$ from the limiting gap coordinates, but place a retained row using its perturbed angle $\hat y+jz$. Denote that time by $\tau_p$ for a row $p$. Use all lifts, shifting time by $-1$ on adding $h$ to a slot. Let
$$
        E'=hZ-p_0 N=Ne',\qquad p_0=hz-e,\qquad
                    O_i=(i+1/2)Z .
$$
If the half period is present, add it to every $O_i$ and gap origin, and use the corresponding normalized angles. Equivalently remove it throughout by symmetry. The indices of the group belonging to this row, translated by $-O_i$, are within $O_R(1)$ of $E'\tau_p$ in the appropriate lift, by $Z/N=z+O(1/N)$. An integer multiple of $N$ is immaterial. At the next period the origin changes by $hZ=E'+p_0N$.

Distinct marked times modulo one are separated by more than $2k+O_R(1)$ in these translated index units, with room for any fixed constant for sufficiently large grids. Indeed different chains give at least $3k-O_R(1)$ by (3), since $Z=T+1$ and a change of lift uses $E'$. Within a chain either the limiting times differ or they coincide and the marking is exactly simultaneous in these coordinates. In the latter case the differences of the row numbers equal the differences of the slots after the common lift by irrationality. The whole finite group at such a mark in each of its slots has to be passed at once. This is where the perturbed angles, as opposed to disjoint perturbations of individual rows, are used.

We construct a nondecreasing step function $\Theta_k(\tau)$ taking values in $k\mathbb Z$ with
$$
 \Theta_k(\tau+1)=\Theta_k(\tau)+E',\qquad
           |\Theta_k(\tau)-E'\tau|=O_R(k).                         \tag{6}
$$
At a mark it passes all the corresponding groups from strictly before to strictly after, leaving a buffer of $O_R(1)$ steps on either side large enough to include the whole groups. Use right continuity. In addition for every gap containing a middle point $\tau$, $I=O_i+\Theta_k(\tau)$ must be a physical horizontal start in the sense of PressureRecovery §2.

Here are details of the choice. On time $[0,1]$ the relevant slot labels are bounded in terms of the seed. Include those for $[-1,2]$, with their immediate neighbors. Every $O_i$ and $E'$ are multiples of $k$. For $\Theta=dk$, a start $O_i+\Theta$ is on a horizontal wall and is physical unless it crosses a vertical wall, that is, unless
$$
                       dk+2(i+1)\equiv0\pmod M.
$$
This uses $Z\equiv2\bmod 2M$. Two consecutive integers $d$ cannot both be forbidden, even by different labels in this bounded list, since $k/M\to1/s$. To make the choice periodic, forbid a candidate only for labels relevant within distance $1/4$ of its time $\Theta/E'$, including neighbors. The same argument applies locally, with a uniformly bounded range of labels after shifting by periods. This rule is periodic under $\Theta\mapsto\Theta+E'$, shifting the labels by $-h$. Between consecutive marks, after removing the fixed buffers, there are at least two consecutive wall samples. Thus at least one is admissible. Use the nearest admissible sample in that interval, resolving ties to the right, and at the mark itself use the interval to its right. The maximum error in (6) is bounded by $O_R(k)$ even at the ends. With no marks use nearest admissible samples on the full line. This proves (6) and the physical requirement for all large grids.

Since $k\mid I$, $TI=I\bmod N$. For $\tau$ in the middle of two adjacent gaps joined by a low step, $I+Z=O_{i+1}+\Theta_k(\tau)$. By the wall comparison PressureRecovery (6), applied to this **self-conjugate** pair with both samples in compact interiors,
$$
                       B_{I+Z}-B_I\ge-o(1).                       \tag{7}
$$
In particular no equidistribution on the small interval between two nearly coincident marks is required.

## 4. Uniform comparison over all ordered tests

In each limiting gap call the complement of the two end strips of time width $\delta$ the middle. Use $\delta$ smaller than one tenth of each positive drop of consecutive left or right endpoints and of each gap length. Also keep the retained non-site rows strictly in the middle, for the fixed $R$ and all sufficiently large $k$. All retained groups at limiting sites are outside the middle samples. A point in the middle used in (6) samples the actual gap a fixed distance from its ends. Consider the function
$$
            b^s_i(\tau)= B_{O_i+\Theta_k(\tau)}
$$
there. It has bounded variation at fixed $\delta$. By (5) and the rule for passing the groups, if $\tau_1\le\tau_2$ in this middle,
$$
 b^s_i(\tau_2)-b^s_i(\tau_1)\ \ge\
 \beta e(\tau_2-\tau_1)-\mathcal Q
              \sum_{\tau_1<\tau_p\le\tau_2} f_p-\nu-o(1).         \tag{8}
$$
The sum uses just the retained non-site rows in this gap. The error bound is uniform. In fact the sampled interval meets each such group in its entirety or misses it, and (6) changes the length divided by $N$ by $o(1)$. No sample in this interval passes a reset. The lift conventions give the same functions in equivalent gaps.

Subtract $\beta e\tau-\mathcal Q\sum_{\tau_p\le\tau} f_p$, take the running supremum starting at the left edge of the middle, and add the same function back. By (8) this changes $b^s_i$ by between zero and $\nu+o(1)$. Call the result $b^k$. In the phase coordinate $y$ it satisfies
$$
               db^k\ge \beta\,dy-\mathcal Q\sum_p f_p\delta_{y_p}
                                                                    \tag{9}
$$
in the middle, with $\delta_{y_p}$ denoting unit point mass at the **perturbed** position. Away from the two ends of the middle use right continuity. On the strips extend $b^k$ with slope $\beta$ in $y$ and with constants as in PressureRecovery §6.2. Specifically take $M_\delta$ bounding the middle values in magnitude plus $1+\beta$, with $\delta M_\delta\to0$ by (13) there, using half the strip width for the bound on the sampled values. Choose large negative starting values of magnitude between $20 M_\delta$ and $40(h+1)M_\delta$ at left strips and large positive ones at right strips. In each run of equal limiting endpoints order them increasingly by gap number with increments $20M_\delta$. Thus the interface jumps are upward, (9) holds throughout each open gap, and no bound is needed at a site.

For $\nabla_z b^k(y)=b^k(y+z)-b^k(y)$ this gives, almost everywhere on low,
$$
  \nabla_z b^k\ge -2\nu-o(1),\qquad
     G\int_{\rm low}\nabla_z b^k\le L+O(\nu)+o_\delta(1)+o_k(1).    \tag{10}
$$
For the first assertion use (7) in middle-to-middle comparisons. If the target is in a left strip then the source is in the left strip with the same left endpoint, since the endpoints are nonincreasing with a positive lower bound on their nonzero drops. The analogous statement holds for a source in a right strip. The strip constants therefore suffice for all remaining comparisons. For the integral estimate, on each middle interval $b^s$ converges in $L^1$ to $b$. The uniformly $o(1)$ change in arguments from the original step functions costs $o(1)$ in $L^1$ by the local variation bound, integrating the variation on the short intervals between arguments. The strips cost $O(\delta M_\delta)$ plus the integral of $|b|$ on them. The two error limits in (10) are taken first in $k$ with all tolerances fixed and then in $\delta$.

For **every** test of OrderedPressure (3), including tests changing with the grid, the continuity and site zeros of $C$ and (9) give
$$
 \beta-\mathcal Q\sum_p C(y_p) f_p
 \ \le\ \int C\,db^k
   =\int w\,\nabla_z b^k\ \le\ L+O(\nu)+o_\delta(1)+o_k(1).
$$
Indeed the mean of $C$ is one. The identity is integration by parts with $C'=w-w(\cdot-z)$. In the last inequality use $w=0$ on high, $w\le G$ and the uniform bound for $\int|w|$ from the bounded total variation of the $U_i$ in FiniteProfiles §2. There is no use of a uniform Lipschitz constant for $C$. Restoring the changed site rows in the sum costs $o_k(1)$ uniformly by §3. The previously clamped rows outside the truncation are constant and have weight zero.

Taking the infimum over tests now gives
$$
  \frac{\gamma+\sigma/\mathcal Q}{Ge}
   \ \le\ D(S,\hat y,\hat u)+O(\nu)+o_\delta(1)+o_k(1)
   \ \le\ D_{\rm reg}(S)+O(\nu)+o_\delta(1)+o_k(1).               \tag{11}
$$
Taking the indicated limits and then $\nu\downarrow0$ proves (4), and completes Theorem 1. $\square$

## 5. At equality

Under (3), suppose $\gamma/(Ge)=D_{\rm reg}(S)>0$. Then $\sigma=0$ and there is a bound depending only on the seed for the **number of strictly fractional entries** of the limiting profiles from the actual packings. Further, writing $d(I)$ for distance to the adjusted centers as in PressureRecovery, one has
$$
      \lim_{\epsilon\downarrow0}\lim_{R\to\infty}\limsup_k
       \sum_{R<d(I)<\epsilon N}|f_I-f_I^0|=0 .                     \tag{12}
$$
In particular these conclusions hold after extraction for global optimizers as in (2) and for strict competitors tending to such a trace to error $o(1/(k\log k))$ in original score units, decreasing $c$ if needed.

For the bound on the number, the regular lists of (11) approach the positive supremum, first taking $k$ large at fixed tolerances, then decreasing the tolerances. Apply (5) of FiniteProfiles. If more than the bound $A$ there were strictly fractional entries on non-site rows of the original list, take any $A+1$ of them. They occur unchanged when $R$ is sufficiently large and make the sum after the largest $A$ bounded below by a fixed positive amount. This contradicts (11). There are at most $h$ site hits per orbit by irrationality. Even counting all entries on them adds at most $h^2$. Each column therefore has finite support about its median, and the bound for the radius after centering at a median is uniform.

For (12), the tail identity of PressureRecovery (8) with $\sigma=0$ also holds in the successive limits with a **fixed** row cutoff $R_0$ sent to infinity after the grid limit. Indeed between $R_0$ and its slowly increasing cutoff the sum of the absolute short-label errors $|E_I|$ has vanishing tail. To see this, on each short row $E_I$ is a difference of two distribution tails relative to the binary reference with uniformly $O(1/N)$ cluster errors, or has the analogous one-ended formula for an exterior cut. At fixed offsets take the limits of these errors, which are summable by the first moment bound. Choose the slowly increasing cutoff to give $o(1)$ in the sum of the individual absolute approximation errors as well, as allowed in PressureRecovery §3. Equivalently, for sufficiently large fixed offsets the bound $|E_I|\le C/(1+R_0)$ off the short rows and the binary reference allow comparison with $|\mathcal G(H_I)|$ there.

Now telescope from $I$ along $I+jT$, $0\le j\le h$, until reaching an index a fixed positive phase distance from the sites, as in PressureRecovery (10). If any iterate meets the short rows of radius $R_0$, use $|f_I-f^0_I|\le C/(1+R)$ directly at the $O(R_0+1)$ possible indices. Otherwise the terminal values contribute $O(\epsilon)$ in sum. The contributing errors $|E|$ are near one of the finitely many phases $X_i+jz$. At phases outside the cut set they cost $O(\epsilon)$ by the pointwise bound of PressureRecovery (4). At the others use the fixed-cutoff version just proved with bounded multiplicity. Send $R\to\infty$ first, then use an arbitrarily large $R_0$ and small $\epsilon$. This proves (12). $\square$

Finiteness here concerns the limiting split profiles. The finite indices of their centers can still move. In particular neither (2) nor (12) is a bound on continuous score variation in the remaining pressure interval.

### Arithmetic regression

Run
~~~sh
python3 -B scripts/peak_paths/wall_sampling.py
~~~
The check uses both half periods and both grid parities. On 21 grids it tests 6,180 pairs of consecutive walls, deliberately excluding one candidate in a chosen slot each time. The physical condition in every slot, the fixed points of multiplication by $T$, the successive translations and 7,661,712 comparisons with other lifts are checked in integers. These are checks of the sampling identities only.

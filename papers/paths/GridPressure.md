# Pressure at the actual finite angles

We sharpen the wall comparison to retain the **first coordinates of the actual centers** and both angular order and angular distances of the **second coordinates**. We use the ordered signed integral $D(S,y,u)$ of [OrderedPressure](OrderedPressure.md). In this note $S$ may have arbitrary ordered real entries respecting its two symmetries. Neither the integral nor the finite optimization (6)–(7) of that note requires the entries to have limiting digit codes.

The small remainder condition in the upper estimate will be obtained after a choice of clipping level. We keep it explicit to separate the two uses of finite recovery.

## 1. The finite data

Use a fixed even ordinary primitive seed with $4\mid h$, $h>4$, and the notation of [WallSampling](WallSampling.md). The number $c>0$ in the small-loss bound can always be made smaller. Take a sequence of packings at separation at least $t^0$ with $\mathcal L_k\le c/\log k$. Use the usual extraction into chains of step $T$, adjusting medians by bounded amounts to centers $C_i$. The other advances are shorter than $T$ by amounts tending to infinity. Use the common half period convention of WallSampling, taking it out of all coordinates. In particular the list of limiting coordinates is $S^*$.

Use the following real table on each grid.

1. Start with the exact lifted site coordinates
$$
    (C_i+1/2)/N=(i+1/2)z'-e' S'_i\bmod1,\qquad
                     z'=Z/N,\quad e'=hz'-p_0,\quad p_0=hz-e .
$$
As in PressureRecovery §6.1 these are nondecreasing in the $S'$ coordinate. Replace $S'_i$ within each chain by the chain average, to obtain $S^k$. This changes each entry by $O(1/N)$ since $Z=T+1$. Use the limiting constants $z,e,l$ in the real table, so that the table sites $(i+1/2)z-e S^k_i$ differ from the grid sites by $O(1/N)$.
2. Use $y=TC/N$ at the first center $C$ of each first-half chain, with a perturbation at most $1/N$ making all the angles regular. On the other half use the exact reflected angle $-z-y$. Denote the list by $y^k$. These choices can avoid the countably many forbidden coincidences both at $S^k$ and at $S^*$. They give errors $O(1/N)$ in the reflected angles as well. A row with integer offset $j$ has angle $y+jz\bmod1$.
3. Use offset laws of total probability one on $[-R,R]\cap\mathbb Z$ for a fixed $R$. As usual $u_i(j)$ is the mass strictly before $j$ and the opposite laws are reflected. Write $D_k(u)=D(S^k,y^k,u)$. Require the comparisons of ImplementRows (1) using $S^k,y^k$.

At this fixed radius all rows, including either adjacent row needed for a comparison, have distance at least $c_0/k$ from the sites and from the beginning of every high interval, for some $c_0>0$. Indeed the conjugate indices are $TC+jT+i$ with bounded $i$, and [PhysicalPrices (1)](PhysicalPrices.md) applies even after translating by a bounded multiple of $T$. The gap lengths, the $z'$ step, and the replacement of the sites and angles above have $O(1/N)$ errors. The same distance assertion applies to the times of a row relative to the endpoints of **any** of the boundedly many lifted slots in the table. This just uses further fixed translations by $Z$. Distinct times of rows are separated in the units $Ne'$ by more than $2k$ plus any fixed constant for all large grids, by [SecondSeparation (2)](SecondSeparation.md) and WallSampling §3. The equalities within one chain persist.

Put
$$
         F_I=N(f_I-f_I^0),\qquad d(I)=\min_i|I-C_i|_N,\qquad
           \epsilon_k=\sqrt{\log k/k},\quad \omega_k=\log k/k .
$$
Here $f^0$ places the entire masses at the centers. All the estimates below also apply if the input centers are at bounded offsets from the medians of a different packing, provided the bounds of PressureRecovery (3)–(4) and its wall estimate hold for the input and the stated physical and angular separations hold for the centers.

**Theorem 1 (upper estimate).** Suppose for some fixed $K_0,R_0$
$$
               \frac1N\sum_{d(I)>R_0}(|F_I|-K_0\log k)_+
                                               =O(1/k).            \tag{1}
$$
For sufficiently large fixed $R$ there are laws $u$ as above, obtained by clamping the actual normalized positive masses to $[-R,R]$ and changing their fractions by $O(1/k)$, such that
$$
   \frac{\Gamma(\delta(Y))}{Ge}
            \le D_k(u)+O(\omega_k)
            \le D_{\rm reg}(S^*)+O(\epsilon_k).                   \tag{2}
$$

**Theorem 2 (lower estimate).** For every such finite list of offset laws satisfying the comparisons, if $D_k(u)$ stays bounded below by a positive constant, there is an actual packing at **strictly greater** separation than
$$
                             t(D_k(u)-C/N)                         \tag{3}
$$
for a sufficiently large fixed $C$. Its mass array differs from the specified laws at these centers, scaled by $A$, by $O(1/N)$ in total absolute mass. All wall retreats vanish. This construction only uses the center conditions, the comparisons and the separations preceding Theorem 1.

The errors in (2)–(3) concern dimensionless pressure. The hypotheses and bounds are uniform for fixed bounds on the constants used and a fixed radius on each extracted sequence. We prove them in the next sections.

## 2. Selecting the finite laws

Normalize the positive masses separately on the nearest-center arcs. By PressureRecovery §2 the negative mass and the total errors in the cluster masses are $O(1/N)$. In each arc use the cumulative formula [FiniteRecovery (5)](FiniteRecovery.md). Off $d(I)\le R_0$ it gives an $O(1/k)$ bound for the cumulative tails by (1). Clamp the laws to $[-R,R]$ with $R>R_0+3$, making opposite choices by reflection. Write $f^c$ for the corresponding mean-zero odd primitive, $H^c$ for its short labels. With
$$
          K=(K_0+1)\log k,\qquad t_I=[F_I]_K/N
$$
where $[\,]_K$ denotes symmetric clipping, we have
$$
 \sum_I |(f_I-f_I^0)-(f_I^c-f_I^0)-t_I|=O(1/k),\quad
 \|t\|_\infty+\operatorname{Var}(t)=O(K/N).                        \tag{4}
$$
Indeed within distance $R$ use the cumulative formula, with the $O(1/k)$ tail bound at the two clamp ends. The finite primitive relative to the reference is zero outside these offsets, by summation of the affected masses and reflection. The remaining sum is bounded by (1). The total negative variation of $F$ inside the gaps is bounded, by the diagonal estimate, giving the variation bound after clipping including all resets.

At the retained rows the actual horizontal comparisons with low conjugate imply
$$
                        u_{i+1}(j+1)\ge u_i(j)-O(1/k)
$$
for the internal consecutive columns before modification. Indeed the conjugate binary label is low by §1 and remains within $O(1/k)$ of zero by the distance bound and PressureRecovery (4). At an internal start use FiniteRecovery (6), with zero margin and the two clamped cumulative fractions. The clamping at either external row gives the comparison automatically. These starts are in the open reflected squares since the centers stay a fixed physical distance off walls. Add to the fractions on the rows $-R<j\le R$ a constant per column increasing by a sufficiently large constant times $1/k$ per column, centered on each chain, then clip to $[0,1]$. These are the required laws. Reflection can be used on the opposite chains because a link with row phase $y_j$ reflects to the one with phase $-z-y_j$. The change costs $O(1/k)$ in (4). In what follows use the modified $f^c,H^c$.

## 3. A bounded correction usable for all tests

Write $\gamma_k=\Gamma(\delta(Y))$ and define
$$
  D_I^c=\theta'_k\mathcal G(H^c_{TI}),\qquad
  L_t=\sum_I\theta'_k(A-2H_I^0)(t_{I+T}-t_I),\qquad
  \beta=\mathcal Q\gamma_k+L_t .
$$
These are the grid constants of PressureRecovery, so $\theta'_k=\theta+O(1/N)$ and $A=A_*+O(1/N)$. We have $\beta=O(1)$ by (4) and the bounded absolute sum of $f-f^0$. Uniformly on any interval of allowed diagonal steps,
$$
             F_b-F_a\ge \beta(b-a)/N
                              +\sum_{a\le I<b}D_I^c-O(1/k).      \tag{5}
$$
For this, the actual short penalties are the core penalties plus the indicated linear functional of $t$ at each conjugate index, with absolute error summing to $O(1/k)$. The error array in (4) costs this much by boundedness of all labels. The change in coefficient from the core to the binary reference occurs on a fixed number of short rows, and the square term costs $O(K/N)$ by the absolute sum bound on $t$. By (4) the variation of the linear array is $O(K/N)$, so the interval mixing error is $O(K\log N/N)=O(1/k)$ by MovingPeak (6). Now use the diagonal inequality as in WallSampling (5).

Apply [PairedCorrection Lemma 1](PairedCorrection.md) to $w_I=\beta/N+D_I^c$ with clipping height $2K$. There are $O(1+N/(kK))$ exceptional indices above height $2K-C_1$ by (1). The difference between the two clippings at $2K$ and $K$ has normalized absolute sum $O(1/k)$, again by (1) and the fixed number of core indices. Thus there is an array $\chi$ with
$$
 \begin{gathered}
       \|\chi\|_\infty+\operatorname{Var}\chi=O(K),\qquad
                 \frac1N\sum_I|\chi_I-Nt_I|=O(1/k),\\
       \nabla\chi_I\ge w_I\quad\text{off centers},\qquad
       \nabla_Z\chi_I+\nabla_Z\chi_{TI}\ge-O(1/k)
                                  \quad\text{on eligible starts}.
 \end{gathered}                                                     \tag{6}
$$
An eligible start is physical with both binary long labels low. This argument uses only the wall and primitive estimates in PairedCorrection, so it still applies under the alternative input conditions stated before Theorem 1. Let $\mathcal B$ be the low starts of the binary reference, without any physical exclusion. Then
$$
                  \frac GN\sum_{I\in\mathcal B}\nabla_Z\chi_I
                                               =L_t+O(1/k).        \tag{7}
$$
Replace $Nt$ by $\chi$ using (6), change the short step to the long step using variation, and change the binary labels at the bounded number of different starts. These last two errors are $O(K/N)$, as is sufficient also for coefficient rounding. Finally use zero total increment to get twice the contribution on low, with $2\theta A_*=G$.

## 4. Ordered tests at moving sites

We use the table of §1 including all rows $-R<j\le R$, with or without a charge. In each of its gaps take left and right strips of width $\delta$ in time, choosing
$$
                            C_2/k\le\delta\le C_3/k .
$$
Use the sampling function $\Theta_k$ of WallSampling §3 with these marks. Its error is $O(k)$ in index units with a fixed constant. In fact the nearest admissible wall in an interval of marks is within $3k+O_R(1)$ of any target in that interval, if the target is closer to that wall than to any other admissible wall there. This follows from the two consecutive candidates property, also after removing the fixed buffers. Choose $C_2$ large enough for the sampled middles to remain in the actual gaps, including an error of $O(1/N)$ in site and origin coordinates. We may choose $\delta$ with all strip interfaces at distance greater than twice this maximum sampling error plus the fixed buffers from every marked time, measured in step units. Indeed the numbers of marks, relevant lifts and interfaces are bounded. Exclude the finitely many intervals of width $O(1/k)$ in the choice of $\delta$, taking $C_3$ sufficiently large. Marks in the strips will be omitted.

On each middle sample $\chi_{O_i+\Theta_k(\tau)}$ with $O_i=(i+1/2)Z$. A diagonal interval between samples in that same middle meets exactly the groups of the intervening marks in that gap, with the endpoint convention of WallSampling. The sum of the $D_I^c$ in a group is $-2\theta'_k A^2 f_j=-\mathcal Q f_j+O(1/N)$ by ImplementRows §3.1. Formula (6) therefore gives (8) of WallSampling with $\beta$ as here, using the middle marks only and error $O(1/k)$. At a low comparison between middles we have the exact translation by $Z$ between the sampled indices. Both are in the actual interiors of their specified gaps, hence the source is low. The source is self-conjugate and physical, giving a single horizontal difference at least $-O(1/k)$.

Construct $b^k$ by the running supremum and the strip extension of WallSampling §4, using constants of size $O(K)$. In ordering the strip constants, include consecutive drops of left endpoints of size at most $2\delta$ in a single run, and do the same for right endpoints. No run extends a full turn since the total drop per turn is one. On a low comparison a target in a left strip implies its source is in a left strip of that same run, and a source in a right strip implies the corresponding property for its target. Thus (9) of WallSampling holds inside the gaps with the middle marks and
$$
        \nabla_z b^k\ge-O(1/k)\quad\text{a.e. on low},\qquad
                 G\int_{\rm low}\nabla_z b^k=L_t+O(K/k).         \tag{8}
$$
Indeed, as step functions on the phase circle the changed samples cost $O(K/k)$ in $L^1$ by (6) and the maximal change of argument. This includes replacing the slope of the time map $e'$ by $e$, since relative time is bounded in the finitely many lifts and $e'-e=O(1/N)$. The strips cost $O(K/k)$, and the change in the low set or the translation in (7) costs $O(K/N)$ by variation and the endpoint errors.

A mark omitted in a strip has coefficient $C/(Ge)$ at most $\delta$ in any test by the end bounds in ImplementRows §4. There are only a bounded number of them. Apply the integration by parts of WallSampling §4 with (8), using $\int|w|=O(1)$ uniformly even at these varying sites. We obtain
$$
                       \gamma_k/(Ge)\le D_k(u)+O(K/k).
$$
This proves the first upper estimate.

### Returning to the limiting sites

The difference $\|S^k-S^*\|_\infty$ in a period is $O(\epsilon_k)$ by DigitPrices Theorem 2. To show $D_k(u)\le D_{\rm reg}(S^*)+O(\epsilon_k)$ one must allow the set of required horizontal comparisons to change. Here is a finite version of the site interpolation in ImplementRows §4.

Use the **same angles** and move the sites. By extraction, along each orbit take the limiting site meetings, which are finite by irrationality. Include all runs meeting the truncated rows or their adjacent links, adding finitely many constant rows at the two ends if needed. Only links adjoining a site meeting can change low membership since the two ends of a high interval are a site and a site minus $z$. In a run write the successive site hits in the limit as $X_v,\ldots,X_{v+m-1}$. If one row in the run is within $C_4\epsilon_k$ of its limiting site, then all are, with the same oriented error in the table with sites $S^*$, since the sites advance exactly by $z$. Otherwise no change of membership is possible for $C_4$ sufficiently large. Use the following argument on the former runs.

At the moving table sites, among the links from just before the run through its last row there is exactly one high membership. To see this, in lifts compare each row with the corresponding moving site. The signed differences are nondecreasing because site advances are at most $z$. The preceding site in the extended comparison has strictly negative difference and the following one strictly positive, by the nonzero drops at both ends of the limiting run. The link from a row just before a site to a row just after the next site is precisely a high link. This includes a crossing at either end of the run and the small nonzero drops inside it. All signs are strict by regularity. The same argument applies at $S^*$. Thus one may move the single missed comparison as in ImplementRows §4. Explicitly, if the column vector in one row is $u$, the smallest admissible next vector across a low link is
$$
             F(u)_i=\max(u_i,u_{i-1}),\qquad u_0=0 ,
$$
and across a high link it is $u$ itself. The two maps commute and are isotone. With the row just before and just after the run fixed, fill the intervening rows from the first by these minimal updates for the new order. The last comparison to the fixed final row is possible since the product of the updates is unchanged. Use reflected lists on reflected chains.

All changed or crossed rows have coefficients $O(\epsilon_k)$ uniformly over the tests in both tables. In a table where a row lies on the other side of a site use the corresponding adjacent gap. After omitting those rows in both integrals the retained weights, slots and times agree. The cuts of OrderedPressure §1 have the same allowed slot range except on a set of $x\bmod1$ of length $O(\epsilon_k)$, by the formula involving $p(x)$ and $p(x+a)$. Each integrand is bounded uniformly since the number of rows and relevant lifts is bounded. This proves the desired change estimate. The new list remains a partition into chains of equal $S^*$ within each chain, and the angles are regular there too. This proves Theorem 1. $\square$

## 5. A construction with the same angles

We give the precision details in the construction of [ImplementRows §§2–3](ImplementRows.md). It is enough to have a fixed number of rows, the distance conditions of §1, and the stated $O(1/N)$ accuracy of the table sites and row locations. We need only a sufficiently large **constant** lower separation between distinct marks in step units, and likewise from all slot endpoints. The stronger distances of §1 suffice.

Mix the laws with the uniform law on $[-R,R]$ with fraction $C_5/N$. The pressure changes by $O(C_5/N)$ by the signed test and the coefficient bound. All offset masses now have a floor of $A C_5/((2R+1)N)$. On every long pair associated with the positions (5) of ImplementRows for $-R\le j\le R$ the core sum of long labels is at least $A C_5/((2R+1)N)$. Indeed the conjugate long label is binary with the prescribed sign by §1. At low conjugates use the uniform-law strict differences, including at the external cuts. At high conjugates use the uniform improvement from the lower bound $-A$. The formulas for the core labels are exact because the offsets are bounded and the margins between chains diverge.

Use the dual table of OrderedPressure (6)–(7) on the mixed rows. All its maximizing variables $w_p,H_i$ can be **chosen** bounded independently of grid size. For each order of the subdivision the inequality matrix is fixed, the right sides are bounded and the finite optimum is attained at a vertex because there is no line. There are only finitely many orders including ties. Take $v_0=0$ for its primitive. Make $w_p$ smaller by $C_6/N$ on every row, and increase the $H_i$ by a fixed multiple of $C_6/N$ large enough to ensure $V_i\ge C_6/N$ on every low cell. All changes cost $O(C_6/N)$ in (7). When referring to this slightly changed table write $\sigma=\sum H_i$.

Build the correction $\chi$ of ImplementRows §3.1 with slope $\mathcal Q\sigma/e'$ in phase. On every group give each individual step an increment in excess of $D_I^c$ plus the ordinary linear increment by at least $C_7/N$, where $C_7$ can be taken as large as needed by taking $C_6$ sufficiently large. Indeed the available total extra increment is $-\mathcal Q w_p$, and the individual lower bounds before margins sum to $-\mathcal Q f_p+O(1/N)$ over a bounded number of steps. All the steps remain bounded. Use the same horizontal translations for non-row jumps and the same one-step mismatch rule for tied rows of a chain as in ImplementRows. The rule is exact, as the successive transition locations differ by $Z-1$. For every comparison not already having the stated core margin it gives a common cell on which to evaluate $V_i$ at the source. Explicitly the intermediate samples of a group are exempt in both directions by the core margin. The only source at a change of side between two successive tied rows is $TC+jT-1$, also exempt. Row times at distinct marks retain their order after the bounded roundings in step units. If a non-row jump is within a bounded number of steps of another neutral jump, the common times without rows may be rounded together, in their order, across all slots where needed. At a boundary of a rounded group one uses either extreme cell. This rounding keeps all such jumps nonnegative in the primitive.

Use end strips of width $C_8/N$ and slope as in the middle. Take $C_8$ fixed large enough to accommodate rounding and the difference in site coordinates. These strips contain no row jump. Order the strip constants as in §4, grouping drops of at most $2C_8/N$, using bounds of fixed size sufficient for all the middle values. If some steps of a low comparison lie on opposite sides of a slot endpoint in the real and grid tables, the corresponding strip estimate applies. In detail, use the time coordinate from $z',e'$ on the grid, classify each sample according to distance from the two **table** ends (including any samples just beyond an end in its strip), and use the same time on passing by $Z$ to the next slot. A target in a left strip still implies a source in a left strip in the same run, by the $O(1/N)$ site error and choice of $C_8$. The other end is the same. Middle comparisons use actual low cells of the table. Neutral jumps corresponding to ends of third gaps can be rounded at the same time in the two middle gaps. Positive jumps at the interfaces preserve the required diagonal inequality.

Take the odd part. As in (7) of ImplementRows, we obtain with $\beta_k=\mathcal Q\sigma/e'$
$$
 \begin{split}
  \nabla\chi_I&\ge\beta_k/N+D_I^c+
                      (C_7/N)\mathbf1_{I\text{ in a row group}}
                                           &&\text{off centers},\\
  \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge\mathcal Q C_6/N
                            &&\text{on pairs without core margin},\\
  \beta_k-\bar L_k&\ge\mathcal Q Ge D_k(u)-O(1/N),\\
  \bar L_k&=N^{-1}\sum_I \theta'_k(A-2H_I^c)\nabla_T\chi_I .
 \end{split}                                                       \tag{9}
$$
Here the row groups use $-R<j\le R$. The condition without core margin in (9) concerns pairs with both binary labels low outside the changed starts and their conjugates. The set of exempt starts used for a transition in either direction has positive long sum, and is also protected after reflection by the reflected transition or its core long sum. More explicitly one may require the estimate on all pairs for which the mixed core sum is less than $A C_5/((2R+1)N)$, a reflection-invariant condition. For the mean use the same calculation as in ImplementRows. The number of jumps is bounded, the replacement of steps and labels costs $O(1/N)$ and every displaced jump location and strip has width $O(1/N)$. Hence the mean error is $O(1/N)$, including at small cells. The supremum and variation of $\chi$ have fixed bounds independent of $C_5,C_6,C_7$ once $k$ is large depending on them.

Finally add $\chi/N+p'$ to the core primitive with $p'$ as in ImplementRows §3.3. This changes the masses by $O(1/N)$ in absolute sum and the $T,Z$ differences of $p'$ are $O(1/N^2)$. Choose $C_5$ large enough to protect the centers and the long pairs with core margin against all the bounded corrections. Choose $C_6,C_7$ large enough for the other long pairs, including the required increase $O(B/N^2)$, and the coefficient errors $O(|D_I^c|/N)$ in the diagonal comparisons. Off the groups the remaining diagonal error is $O(1/N^2)$ in the units of PressureRecovery (3). Take $C$ in (3) sufficiently large to cover this and the mean error in (9), with strict room. These choices are possible in this order by the uniform bounds just noted. All other comparisons retain their fixed margins as in ImplementRows and all wall normal displacements vanish. This proves Theorem 2. $\square$

The upper and lower errors are of different orders. In particular (2) does not keep the accuracy of (3) for motions involving a single diagonal step of a center.

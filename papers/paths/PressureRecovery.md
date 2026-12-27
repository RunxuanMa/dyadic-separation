# Recovering pressure from mass outside the narrow rows

For the primitive even levels we prove a score identity for **all global optimizers** in the bounded-loss range of [DigitPrices](DigitPrices.md). The one-sided comparison there becomes a two-sided estimate with the actual median prices. A small amount of mass a physical distance away from a median could have had a leading effect at this scale. We show how to recover the pressure it consumes by a packing with concentrated masses, at the same median indices up to bounded shifts. The proof keeps the order of the grid points even if several conjugate phases approach the same point.

## 1. The statement

Use a fixed seed of [EvenReturns (1)](EvenReturns.md), the variable $\Gamma$ of [ThinPressure (1)](ThinPressure.md) and the loss and prices of DigitPrices. In particular if $t$ is a unit-square separation,
$$
 \Gamma(t)=\frac{N^2}{2B\mathcal Q}((\ell t)^2-u^2),\qquad
  G=2\theta A_*,\quad \mathcal Q=2\theta A_*^2,\quad
 \mathcal L_k(Y)=\frac{32k}{D A_* c_1}(F_n(t^0)-S(Y)).
$$
Define
$$
          L_k(m)=\sum_{0\le i<r}(p_{m_i}-p_{k,i}^{\min}) ,
       \qquad p_j=(P_j-\min P)/c_1 ,
$$
where $m_i$ are the first-half medians and the minima are taken on the position intervals of DigitPrices (1).

**Theorem 1.** For $\delta(Y)\ge t^0$ with $\mathcal L_k(Y)$ bounded, put $a_k(Y)=\mathcal L_k(Y)-L_k(m)$. We have $a_k(Y)\ge-o(1)$. On every subsequence with $\liminf a_k(Y)>0$ there is a further subsequence with packings $\widetilde Y$ satisfying
$$
       \Gamma(\delta(\widetilde Y))\ge\Gamma(\delta(Y))+\eta ,
          \qquad \mathcal L_k(\widetilde Y)=L_k(m)+o(1)            \tag{1}
$$
for some $\eta>0$.

In particular, uniformly over $t\ge t^0$ where $\mathcal L_k$ of the optimum is bounded, every optimizer satisfies
$$
                        \mathcal L_k(Y)=L_k(m)+o(1).              \tag{2}
$$
The same holds if $S(Y)\ge F_n(t)-o(1/k)$ and $\delta(Y)\ge t$, or for strict packings $\delta(Y)>t$ with $S(Y)\ge F_n(t+)-o(1/k)$ and bounded loss. This includes the whole comparison interval of [ExtraRows (2)](ExtraRows.md) at each eligible seed.

Here $L_k(m)$ still uses the **finite** prices, which may exceed the minimum prices of the limiting codes. Equation (2) does not replace them by the latter.

## 2. Reference and remainder

Take subsequences freely, using [StrictLinks (1)](StrictLinks.md) and [EvenReturns §§2–3](EvenReturns.md), as justified for a bounded loss in [PhaseCodes §3](PhaseCodes.md). Denote the restored masses by $x_I$ as in [CornerScale (7)](CornerScale.md), reserving the phase coordinates in DigitPrices for the limiting sites. Use the short and long labels $H_I,Y_I$ of CornerScale and $\mathcal G(w)=w(A-w)$. For the actual separation,
$$
 \begin{gathered}
 N d_I x_I\ge \mathcal Q\,\Gamma(\delta(Y))/N+\theta'_k\mathcal G(H_{TI}),
                  \qquad d_I=1+O(N^{-1}),\quad\theta'_k=\theta+O(N^{-1}),\\
 \sum |x_I^-|=O(1/N),\qquad \sum|\mathcal G(H_I)|=O(1).
 \end{gathered}                                                    \tag{3}
$$
Pass to a limit $\gamma\ge0$ of the bounded $\Gamma(\delta(Y))$.

Join consecutive medians where the signed margin $T-(m_{i+1}-m_i)$ stays bounded, taking all remaining margins to tend to $+\infty$. There is at least one break. No chain is fixed by reflection since the limiting first-half coordinates lie strictly between 0 and 1 by DigitPrices. Adjust the medians by bounded integers to centers $C_i$ in exact chains of step $T$, using the reflected copies $-1-C_i$. The margins are now all nonnegative in the indicated lifts. Write $f^0$ for the odd whole-atom primitive at these centers, and $H^0,Y^0$ for its binary labels. Set
$$
        b_I=f_I-f^0_I,\quad B_I=N b_I,\quad
        E_I=H_I-H_I^0=b_{I+T}-b_I,\quad
        d(I)=\min_i |I-C_i|_N .
$$
The subscripted $B_I$ is unrelated to $B$ in the length scale. The cluster total errors are $O(1/N)$ and the summed absolute first moments about the centers are bounded. Consequently
$$
 \sum|b_I|+\sum|E_I|\le C,\qquad |b_I|\le C/(1+d(I)).             \tag{4}
$$
Outside $d(I)<R$ the total variation of $b$, including end cuts, is $O(1/R)$ for $1\le R\le N$. Indeed on the intervening midpoint arcs the values are $O(1/N)$ by oddness, the cluster total errors and the mass bound there. Sum the tails from those arcs, using the first moment to sum the absolute cumulative tails. These are the estimates of [MovingPeak §1](MovingPeak.md), applied to a fixed number of sites.

Away from the limiting sites $X_i$ extract a local $L^1$ limit $v$ of the step functions $B_I$ on cells of length $1/N$. It has locally bounded variation and $\int|v|<\infty$. On compact subsets off the limiting cuts $X_i,X_i-z$, $NE_I$ tends locally in $L^1$ to
$$
                    V(t)=v(t+z)-v(t).
$$
This follows by translation continuity and the local bounds, and holds for $N(Y_I-Y_I^0)$ as well. We have $V\ge0$ almost everywhere on low by the comparison of two low phases in ThinPressure §3. Define
$$
                         L=G\int_{\rm low} V.                    \tag{5}
$$
The integrated linearized penalty on the regular part is precisely $L$ since $\int V=0$.

### A wall estimate

The total wall retreat before restoration in enlarged units is $O(B/k)$. In fact the physical medians stay away from all walls by [PhysicalPrices](PhysicalPrices.md). Each diagonal incident to a wall therefore has starting index at least $ck$ steps from the centers, also in reflected copies. The absolute sum of $x_I$ on them is $O(1/k)$ by the moments. The gain of squared length on restoring such a diagonal dominates a positive constant times the sum of its endpoint normal retreats, since both components stay away from zero. Sum the restored excess over the required length using the exact expression of CornerScale (7) and (3). The result is $O(B/k+B/N)$, proving the assertion since every wall point has such a diagonal.

Call a horizontal start *physical* if its step of two grid columns does not cross a vertical wall in its interior. These starts include endpoints on walls and horizontal edges along a wall. Others need no length test for a construction by reflection. At physical starts with $Y_I^0=Y_{TI}^0=0$ and $B_I,B_{I+Z},B_{TI},B_{TI+Z}$ bounded by any fixed constant, the actual inequalities give
$$
           B_{I+Z}-B_I+B_{TI+Z}-B_{TI}\ge-o(1).                 \tag{6}
$$
Indeed restoring a vertical wall increases the horizontal component in the oriented copy. The restored vertical difference is $O(B/N)$, and the actual one is $O(B/N+B/k)$ by the retreat bound. Thus the restored horizontal component is at least $u-O(B^2/k^2)$. Use its exact expression $u+B(Y_I+Y_{TI})/(2v_0)$, with $v_0=k/\sqrt{M^2+k^2}$, and $NB=O(1)$. This also covers a horizontal wall. The set of physical starts is preserved by $I\mapsto TI$ and $I\mapsto-I-Z$.

## 3. Separating the penalties

For a chain of $m$ centers with first center $C$ call
$$
             I=C+iT+j,\qquad -1\le i<m,\qquad |j|\le R
$$
its short rows, including both exterior cuts. Use all the chains, including reflections, and denote the union by $\mathcal D_R$. The rows are disjoint for fixed $R$ on large grids. Indeed their centers are precisely the distinct cuts $C_i,C_i-T$ with duplicates along a chain removed. The exterior margins tend to infinity and distinct limiting sites have a positive gap.

Extract limits of the positive cluster fractions strictly before offset $j$, denoting them on each chain by $u_i(j)$ for $1\le i\le m$. They have summable tails at both ends by the first moments. As in ThinPressure §3, the short labels on each row tend in order to $A_*$ times the differences of the vector
$$
                    (0,u_1(j),\ldots,u_m(j),1).
$$
This follows by summing $x_{I+T}-x_I$ at each cut, with the outside cuts having their other endpoints a diverging number of steps from every center. Thus the limiting penalties form an absolutely summable list. The corresponding long labels divided by $A$ use the limits $u_{i+1}(j+1)-u_i(j)$ with the same conventions for the two exterior constants.

Choose $R_k\to\infty$ sufficiently slowly that these rows are disjoint, $R_k^2=o(\sqrt k)$, and the sum over them of the absolute errors in replacing their penalties by their limits is $o(1)$. We may use $[-R_k,R_k]$ in all chains. Call
$$
           W_I=\theta'_k\mathcal G(H_I)\mathbf1_{I\notin\mathcal D_{R_k}}.
$$
After another extraction there is a $\sigma\ge0$ such that
$$
 \begin{split}
  \sum_I W_I &\longrightarrow L+\sigma,\\
  \sum_{a\le I<b} W_{TI}
     &=(L+\sigma)(b-a)/N+o(1)
                     \qquad (0\le b-a\le N)                     \tag{7}
 \end{split}
$$
uniformly in the lifted interval. More precisely, with $\mathcal D$ the limiting cut set,
$$
   \sigma=\theta A_*\lim_{\epsilon\downarrow0}\lim_{k\to\infty}
      \sum_{\substack{I\notin\mathcal D_{R_k}\\
                 \operatorname{dist}(I/N,\mathcal D)<\epsilon}} |E_I|.       \tag{8}
$$
One may take a decreasing sequence of radii and extract the indicated limits.

For the proof, $H^0$ is binary. On the complement of the short rows $\|E\|_\infty+\operatorname{Var} E=O(1/R_k)$ with endpoint cuts by (4). Thus the square term is negligible in absolute sum. Away from the limiting cuts use local $L^1$ convergence to obtain (5) by exhaustion. In the $\epsilon$-neighborhood the error of replacing $(1-2H_I^0/A)E_I$ by $|E_I|$ in the sum is $O(\epsilon+1/R_k)$. Indeed $H_I\le A+C/N$ and
$$
                 H_I^-\le C/N+C\sum_{j=0}^{J}
                               (|x_{I+j}|+|x_{I+T+j}|)
$$
for a fixed $J$ by [StrictLinks §2](StrictLinks.md) with its error scale $O(1/N)$ from (1) there. The latter sum off the short rows costs $O(1/R_k)$ by the first moments. This proves (8) and the first limit in (7).

Finally $\sum |W_I|\le C$ and $\operatorname{Var} W=o(1)$ by the same bounds and the finitely many binary cuts. The positive and negative parts separately have these properties. Every weak limit of either part transported to $TI/N$ is invariant under rotation by $z$, since an index change by one costs at most its total variation and $T/N\to z$. Hence the limit is uniform by irrationality. This follows, for instance, by testing all nonconstant Fourier modes. Uniformity over intervals follows by a fixed fine partition and positivity, then subtraction, using $T^2=1\bmod N$. This completes (7).

## 4. What the score can lose outside the medians

We claim
$$
             -o(1)\le a_k(Y),\qquad
                         \limsup a_k(Y)\le C\sigma .              \tag{9}
$$
The lower estimate is DigitPrices (12). For the other direction first observe that
$$
 \lim_{\epsilon\downarrow0}\limsup_k
                   \sum_{R_k^2\le d(I)\le\epsilon N}|b_I|\le C\sigma.       \tag{10}
$$
Among $I+jT$, $0\le j\le h$, at least one is a fixed positive phase distance from all sites, uniformly in $I$. Indeed $h+1$ consecutive iterates of the limiting irrational rotation have a positive minimum separation. Telescope from $I$ to such an index using $E$. If any of those iterates meets the short rows, bound $|b_I|$ directly by $O(1/R_k^2)$, at $O(R_k)$ possible indices. Otherwise the terminal value is $O(1/N)$. Each contributing $E$ is within $2\epsilon$ in phase of a point $X_i+jz$ for large grids. Those finitely many points outside $\mathcal D$ contribute $O(\epsilon)$ in total by (4), and at the others apply (8) with multiplicity at most $h+1$. This proves (10).

The score formula of [FourOrbits (3)](FourOrbits.md) holds with two-sided error $O(k^{-2})$ here. Indeed the wall cost is $O(nB/(k\ell))=O(k^{-2})$ by §2, and the Taylor error is $O(n^2B^2/\ell^2)$. The mass errors per cluster and the total negative mass cost $O(k/N)$ in primitive units. For the positive masses inside distance $2R_k^2$ of the centers, (2) of PhysicalPrices gives $o(1)$ total cost from replacing $P_I$ by its center value. For distances above $\epsilon N$, use $|P_I|\le Ck$ and the first moment bound. In between, $|P_I-P_{C_i}|\le C|I-C_i|_N$ by bounded increments. The sum of the first moments over this middle region is at most
$$
            C\sum_{R_k^2\le d(I)\le\epsilon N}|b_I|+O(\epsilon)+o(1) .
$$
In fact along each side of each cluster the positive mass beyond a cut is at most the absolute primitive there up to $O(1/N)$, from (3) and the midpoint bound in (4). Each mass in the middle region is counted at least a fixed fraction of its distance in the cumulative sum. Use (10), then the price normalization of DigitPrices (12) and the $o(1)$ cost of the bounded center adjustments. This proves (9).

## 5. Finite rows with strict horizontal margins

We now construct competitors whenever $\sigma>0$. All small constants used in the construction are fixed before the final grid limit. Put
$$
                          \beta=\mathcal Q\gamma+L+\sigma .
$$
Write $\nabla\chi_I=\chi_{I+1}-\chi_I$ and $\nabla_Z\chi_I=\chi_{I+Z}-\chi_I$.

**Lemma 2.** Given $\nu>0$, we can construct a mean-zero odd primitive $f^c$ with nonnegative masses of total $A$ at each cluster supported within fixed radius $R$ of $C_i$, positive at each center by a fixed margin. The short and long labels $H^c,Y^c$ have bounded supremum and variation. With
$$
                       D_I^c=\theta'_k\mathcal G(H^c_{TI})
$$
the following conclusions hold for all sufficiently large grids.

* The sum of $|D_I^c|$ is bounded by a constant independent of $\nu$ for $\nu<1$. Its support is contained in a fixed number of indices, allowed to depend on $\nu$. At every physical horizontal start $Y_I^c+Y_{TI}^c$ is either bounded below by a fixed positive number or zero, and in the second case $Y_I^0=Y_{TI}^0=0$.
* On each lifted interval of $P$ steps containing no step starting at a center,
$$
             B_b-B_a\ge\beta(b-a)/N+\sum_{a\le I<b}D_I^c-\nu .  \tag{11}
$$

**Proof.** First take the limiting cumulative profiles in §3 and clamp the offset of each mass to $[-R,R]$, thus moving tails to the outermost available indices. This keeps reflection symmetry. Use these distributions with total mass $A$ on the finite grid. A row of cumulative fractions at $j$ is unchanged for $-R<j\le R$, and is all zero or all one otherwise. Mix these distributions with a sufficiently small positive proportion of the uniform law on $[-R,R]$, the same at every center.

The short labels are given exactly by the successive differences in §3 times $A$ at the affected rows. This follows by the signed-interval rule of CornerScale §3, averaging over the displacements of the centers. The two exterior cuts are a diverging distance from their other ends, so only the indicated profiles enter. The same rule gives the long formulas with $j+1$ in the successor column. All other labels remain binary. By absolute summability of the limiting penalties take $R$ large and then the mixing proportion small. The result satisfies
$$
 \sum_I\left|D_I^c-
       \theta'_k\mathcal G(H_{TI})\mathbf1_{TI\in\mathcal D_{R_k}}\right|
                                                             <\nu/3
$$
on large grids. This includes the fixed truncation endpoints and uses the slow choice of $R_k$. Equation (11) now follows from (3) and (7), since $\nabla B_I=Nx_I$ off the centers and division by $d_I$ costs $O(1/N)$ in total.

To verify the long comparison, at any changed start its conjugate and its conjugate endpoint are at distance $\gtrsim k$ from every center by PhysicalPrices (1). The conjugate label is unchanged from the binary reference in the construction, and the corresponding actual label differs from that reference by $O(1/k)$ by (4). The changed starts are in open tiles. Before the uniform mixture each internal long difference is either unchanged from its limit or nonnegative, since truncation changes only the outer tails and the two boundary differences there can only be nonnegative. If the conjugate binary value is zero, a retained difference must be nonnegative by the actual horizontal comparison (CornerScale (7)) and the profile limit. The conjugate binary values at these finitely many starts can be held constant in units of $A$ by extraction. If the conjugate is high, every difference is at least $-1$ in these units. The exterior differences are always nonnegative.

The simultaneous uniform shift of the whole reference list gives nonnegative long labels everywhere and contains the zero shift with positive weight. Its mean long labels agree with those of the uniform laws by linearity. Thus any pair with an original positive binary label has a strict margin after mixing. The other pairs have nonnegative sums, with only a fixed finite set of possible values in units of $A$. This proves the lemma. $\square$

## 6. Correcting on the actual mesh

We construct a bounded odd grid function $\chi$ of bounded variation. Here and below the bounds may depend on fixed tolerances. It will satisfy for some $\eta_1,\eta_2>0$
$$
 \begin{split}
  \nabla\chi_I &\ge \beta/N+D_I^c+\eta_1\mathbf1_{D_I^c\ne0}
                                           &&(I\ne C_i\text{ for all }i),\\
  \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge\eta_2
                    &&(\text{physical},\ Y_I^c+Y_{TI}^c=0),\\
  \bar L_k&=\frac1N\sum_I\theta'_k(A-2H_I^c)(\chi_{I+T}-\chi_I)
                           \le L+\sigma/4 .                       \tag{12}
 \end{split}
$$
It matters that the first inequality uses the individual impulses $D_I^c$, including positive ones, and that the second is paired. Replacing two close conjugate jumps by a single limiting jump could lose a horizontal test between them.

### 6.1 Middle intervals

Use the exact long step $z'=Z/N$, $e'=hz'-p$, $l'=(c-qz')/e'$ and the sites $(C_i+1/2)/N=(i+1/2)z'-e'S'_i$ up to the common half-period. As in [ThinPressure §4](ThinPressure.md) use lifts $S'_{i+h}=S'_i+1$. They are nondecreasing, with increments $s'_i=(Z-(C_{i+1}-C_i))/(Ne')$ in the chosen lifts. Site midpoints separate the grid samples into gaps. In gap $i$ use $\tau$ in $t=(i+1/2)z'+e'\tau$, with the same half-period shift, and endpoints
$$
         A'_i=-S'_i,\qquad B'_i=l'-S'_{i-q}.
$$
Both sets of endpoints are nonincreasing in $i$. A start with $Y_I^0=0$ maps under $+Z$ from gap $i$ to gap $i+1$ at the same $\tau$. These assertions follow by $qz'=c-l'e'$ and the signed long intervals before the site midpoints, exactly as in ExtraRows §4. Write $A_i',B_i'\to a_i,b_i$.

Fix a small $\delta>0$. In gap $i$ call samples with $\tau<a_i+\delta$ the left strip, and samples with $\tau>b_i-\delta$ the right strip. Take $\delta$ less than a tenth of the shortest limiting gap in these coordinates and of every positive decrease of either limiting endpoint list. All other samples are middle samples. For small $\delta$ one can use bounds
$$
            \max_{\rm middle}|B_I|\le M_\delta,\qquad
              M_\delta\ge 1+\beta+\sum_I |D_I^c|,\qquad
                              \delta M_\delta\to0                \tag{13}
$$
for sufficiently large grids, uniformly in the choice of $\nu$ in Lemma 2. Here $B_I=N b_I$ still denotes the primitive error. In fact the sum of negative increments of $B_I$ within gaps is bounded by (3). At any middle sample there are intervals of length $c\delta N$ on both sides inside the gap, a distance at least $c\delta N$ from its ends. Bound a positive value by the forward average of $|B|$ plus a fixed constant, and a negative magnitude by the backward average plus that constant. The integrals on those intervals are uniformly small as $\delta\downarrow0$ after the grid limit, by local $L^1$ convergence at fixed $\delta$ and integrability of $v$. This proves (13).

Let $J$ bound the number of nonzero $D_I^c$ and take $\eta_1=\nu/(1+J)$. Set
$$
            w_I=\beta/N+D_I^c+\eta_1\mathbf1_{D_I^c\ne0}.
$$
On each middle interval $[d,e_1]$ in integer indices define
$$
                \chi^0_I=\max_{d\le j\le I}
                         \left(B_j+\sum_{l=j}^{I-1} w_l\right).
$$
By (11), $0\le\chi^0_I-B_I\le2\nu$. Its increments there are at least $w_I$. This gives bounded variation because the sum of the negative increments is bounded. The definition uses every intermediate sample, whatever the lengths of the intervals between impulses.

### 6.2 Strips

Extend $\chi^0$ on each strip by taking the increments $\max(0,w_I)$ there and choosing a constant separately on each strip. The total increase on any one strip is at most $2 M_\delta$ if $0<\nu<1$. Choose negative starting constants on left strips, positive ones on right strips. Take their magnitudes between $20M_\delta$ and $40(h+1)M_\delta$. Within every run of equal limiting left endpoints take the constants on the corresponding left strips increasing by $20M_\delta$ per index. Do the same independently on right strips using equal limiting right endpoints. This is periodic on the gap labels since the runs have length at most $h$ and repeat with a translation by $-1$ of both endpoints. At either interface with the middle the increment is positive and larger than $w_I$. At the site reset no lower bound is required.

Consider $Y_I^0=0$. If the target $I+Z$ is in a left strip then the source is also in a left strip, and the limiting left endpoints are equal. In fact $\tau<a_{i+1}+\delta\le a_i+\delta$ and $\tau>A'_i$. If there were a positive drop, these bounds would be incompatible. Likewise a source in a right strip has target in a right strip with equal limiting right endpoints. It follows from the ordered constants that
$$
               \nabla_Z\chi^0_I\ge 10 M_\delta
$$
whenever either sample is in a strip. In the middle the difference is bounded below by $-2M_\delta-2\nu$. Thus at every physical horizontal start with $Y_I^c+Y_{TI}^c=0$ the paired difference is at least $-4\nu-o(1)$. Indeed if all four samples are in the middle, use (6) and Lemma 2. Otherwise the strip estimate suffices.

### 6.3 Strict margin and mean

Take a periodic sawtooth $U$ of slope $h/e'$ in phase between the site midpoints, with right values $U_i$ given by
$$
                       U_{i+1}-U_i=1-hs'_i .
$$
The equations are consistent and give a bounded function of bounded variation after setting $U_0=0$. Its sampled $Z$ difference is 1 wherever $Y_I^0=0$, and its ordinary increment is positive off the reset steps. Add $4\nu U$ to $\chi^0$ and take the odd part, giving $\chi$. The derivative conditions in (12) hold, for example with $\eta_2=\nu$, since short reflection gives $D^c_{-1-I}=D^c_I$ and long reflection preserves the horizontal tests.

The linear functional defining $\bar L_k$ is unchanged by taking the odd part since $H^c_{-I-T}=H^c_I$. The modified labels differ from the binary ones at a bounded number of starts. The mean against $H^0$ differs from its value using $v$ and the limiting binary labels by at most
$$
         C\nu+C\delta M_\delta+
                C\int_{\operatorname{dist}(t,\{X_i\})<C\delta}|v(t)|\,dt
                  +o(1).
$$
Indeed the middle samples differ from $B_I$ by $O(\nu)$ before taking the odd part, the strips have size $O(\delta N)$, and the translated comparison follows by translation continuity in $L^1$. At fixed tolerances all sample functions before translation have uniformly bounded variation. The limiting functional at $v$ equals $L$ by (5). Choose $\delta$ small and then $\nu$ small to obtain (12).

## 7. Exact lengths and the conclusion

Use the correction from [ExtraRows §6](ExtraRows.md) with
$$
 R_I=\theta'_k(A-2H_I^c)(\chi_{I+T}-\chi_I),\qquad
     p'_{I+1}-p'_I=(R_{TI}-\bar L_k)/N^2,\qquad
                       \widetilde f=f^c+\chi/N+p' .
$$
Here $p'$ has mean zero. Its derivative is invariant under $I\mapsto-1-I$, so it is odd. It has supremum and variation $O(1/N)$, and its $T$ and $Z$ differences are $O(1/N^2)$. Indeed the $T$ difference has mean zero and variation at most $\operatorname{Var}(R)/N^2$ by $T^2=1\bmod N$. All constants may depend on the fixed choices of §6.

Use the displacements in CornerScale §3 with zero normal retreats and target
$$
                         \Gamma'=\gamma+\sigma/(2\mathcal Q).
$$
On every physical horizontal step the sum of long labels is positive by a fixed margin or at least $\eta_2/N-O(N^{-2})$ by (12). The horizontal component suffices for the target increase $O(B/N^2)$ over $u$. The right side of (3) for the new diagonal test is
$$
                 D_I^c+(\mathcal Q\Gamma'+R_{TI})/N+O(N^{-2}).
$$
At a center the left side dominates by order $N$. Elsewhere the new mass multiplied by $N$ is bounded below by
$$
         D_I^c+\eta_1\mathbf1_{D_I^c\ne0}
                          +(\beta+R_{TI}-\bar L_k)/N
$$
by (12) and the nonnegative core masses. The coefficient $\widetilde d_I=1+O(N^{-1})$ stays positive, so it can multiply this lower bound. Where $D_I^c\ne0$ the constant margin suffices, and elsewhere
$$
                   \beta-\bar L_k-\mathcal Q\Gamma'\ge\sigma/4
$$
suffices. All other lengths retain their fixed margin. The wall normals vanish and the bounded displacements in units of $B$ respect every wall.

The changes to the core masses have total absolute value $O(1/N)$, by the variation estimates. In $P$ units they cost $O(k/N)$, and the core costs $o(1)$ relative to the medians by its fixed radii and PhysicalPrices (2). This gives $\mathcal L_k(\widetilde Y)=L_k(m)+o(1)$ as in (9). Since $\Gamma(\delta(Y))\to\gamma$, this proves (1) whenever $\sigma>0$, in particular whenever the assumed lower bound on $a_k(Y)$ holds by (9). Such a positive cost discrepancy contradicts optimality or $o(1/k)$ near optimality, including for a strict trace, because the constructed competitor has strictly larger spacing. This proves Theorem 1. $\square$

## 8. Scope of the identity

For example, on the interval of ExtraRows (2), fix on each grid a single tuple of median bands and restrict each median to a subinterval of width $o(\sqrt k)$ in its band. The oscillation of all optimal scores so restricted is $o(1/k)$, by (2) here and the diagonal expansion of PhysicalPrices. Mass redistribution, including splittings in arbitrarily many rows, cannot by itself carry the loss in ExtraRows with the medians so restricted. This is a bound on the diameter of the scores for one tuple. There may be many such tuples, and two distant tuples can have equal scores at a change of optimizer. To bound the total continuous variation one still has to control the finite median prices that can be optimal.

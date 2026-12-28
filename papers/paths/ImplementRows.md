# Realizing the signed pressure table at the minimum phase price

We use [OrderedPressure](OrderedPressure.md) and the score units $\mathcal L_k$ of [DigitPrices](DigitPrices.md). This note gives a converse to the signed cut bound for separate conjugate orbits. The construction permits signed row weights, coincidences forced *within* a chain, and chains separated by a diverging number of indices with zero limiting gap in the successor order. The pressure is measured in units of $Ge$. The spacing at level $d$ is $t(d)$ of [ThinPressure (1)](ThinPressure.md).

## 1. Data and results

Fix the even primitive ordinary seed. Assign any nondecreasing list $x_i\in\mathcal X$ to $0\le i<r=h/2$, and put $S_i=x_i/2$ there. Complete by reflection $S_{-1-i}=-S_i$ and $S_{i+h}=S_i+1$. Write
$$
                   E(S)=\sum_{i<r} E_i(x_i).
$$
Partition the first half into consecutive chains of equal $x_i$ within each chain. Several chains can use the same $x$. A chain of length $m$ has a phase $y$ and a list $u_1(j),\ldots,u_m(j)$, $j\in\mathbb Z$, as in OrderedPressure §1. Each column is nondecreasing from zero to one, with summable tails. Include the reflected chain with phase $-z-y$ and lists $1-u_{m+1-i}(1-j)$. The row phase at $j$ is $y_j=y+jz\bmod 1$. Use a common origin so that $X_i=(i+1/2)z-eS_i$.

Call the data **regular** if the orbits $y+\mathbb Z z\bmod1$ of all chains, including their reflections, are pairwise disjoint and avoid every site. Require
$$
              u_{i+1}(j+1)\ge u_i(j)\quad(1\le i<m)
                    \quad\text{whenever }y_j\text{ is low}.       \tag{1}
$$
Here a high interval ends at $X_i$ and starts at $X_{i+1}-z$ in circular coordinates. Both endpoints are excluded by regularity. Denote the signed integral of OrderedPressure Theorem 1 by $D(S,y,u)$, and let $D_{\rm reg}(S)$ be its supremum over regular data with this $S$, including changes of partition. It is finite by the descent estimate applied after deleting the first and last available slots for $q\ge3$, or directly by grouping rows as below. Indeed for any $q$ a fixed number of consecutive $y_j$ contains a low point by irrationality and the fixed low lengths. The descending intervals for one column pair in rows immediately separated by a low break are disjoint across different blocks. Within each block the length of the list is bounded. Thus total positive weight is bounded by the crossing estimate in ThinPressure Lemma 2.

**Theorem 1.** For any regular data and $0<d<D(S,y,u)$ there are packings on **every sufficiently large grid** of the seed with
$$
                 \delta(Y)>t(d),\qquad \mathcal L_k(Y)\to E(S).     \tag{2}
$$
In particular the same is true for $0<d<D_{\rm reg}(S)$.

**Theorem 2.** Extract the chains and limiting data of OrderedPressure §1 from any sequence of packings at or above $t^0$ with bounded loss. Suppose the orbits of the different chains, including reflections, are pairwise disjoint. They may hit sites. Then
$$
                \lim\frac{\Gamma(\delta(Y))}{Ge}
                      \le D(S,y,u)\le D_{\rm reg}(S).              \tag{3}
$$
Consequently if these are optimizers at spacings $t_k\ge t^0$ with loss tending to $L>E(S)$ and $D_{\rm reg}(S)>0$, then
$$
             \lim\frac{\Gamma(t_k)}{Ge}
              =D(S,y,u)=D_{\rm reg}(S).                            \tag{4}
$$
This includes strict competitors tending in loss units to the strict trace, in the sense that their score difference from that trace is $o(1/k)$. In fact if the spacing limit were smaller, a fixed intermediate $d$ in (2) would contradict the score comparison at **that same grid spacing**. The same argument works for closed optimizers to $o(1/k)$.

## 2. Preparing the masses

We prove Theorem 1. Clamp each distribution of offsets to $[-R,R]$ for sufficiently large fixed $R$. Thus the rows of cumulative fractions are unchanged for $-R<j\le R$, zero below and one above. By absolute summability of the signed weights and (3) of OrderedPressure the error in $D$ tends to zero. Mix with a small fixed positive fraction of the uniform distribution on $[-R,R]$ in each column. The pressure changes by arbitrarily little and every required comparison in (1) is strict for $-R\le j\le R$. At any exceptional link with $y_j$ high the difference $u_{i+1}(j+1)-u_i(j)$ is strictly greater than $-1$. The reflection convention is preserved. We keep a fixed positive margin over $d$.

Use the minimum-price placements of DigitPrices Theorem 1, with the common half period removed by symmetry. Within each block having equal limiting $x_i$ copy a cheapest source after the affine transport of [TwoLimits §3](TwoLimits.md). Namely subtract the position constants $B_i-4e i x_i$ there before taking the minimum. Copy by translates of $Z$. The comparison (6) of DigitPrices applies to all bounded-price sources. The price change for each transport is the difference of the position constants up to $o(1)$ by EvenReturns §5. Thus the total price does not go up by more than $o(1)$, and it cannot go down by a fixed amount by the lower price bound for the prescribed coordinates. Use bounded diagonal shifts to give exact advances $T$ inside each chain. Use further independent shifts of the chains by $O(k^{1/4})$ steps, choosing successive disjoint blocks of shifts of length $\lfloor k^{1/4}\rfloor$ in **decreasing** order, with equally large gaps. This makes the other margins $T-(C_{i+1}-C_i)$ diverge to $+\infty$, where $C_i$ are the resulting centers. The two ends of the half have positive limiting phase margins. Prescribe $TC/N\to y$ for the first center $C$ of each chain by irrationality as in [PhysicalPrices §3](PhysicalPrices.md). All diagonal shifts together cost $o(1)$ in price units by PhysicalPrices (2). Reflect by $C\mapsto-1-C$.

At each center distribute mass $A$ with the indicated offset law. Write $f^c$ for the mean-zero odd primitive with these masses, and $H^c,Y^c$ for its short and long labels of [CornerScale (7)](CornerScale.md). Denote by $H^0,Y^0$ the binary labels with all masses unsplit. Use the midpoint site convention, $z'=Z/N$, $e'=hz'-p$, $l'=(c-qz')/e'$, as in [PressureRecovery §6.1](PressureRecovery.md). Its gap endpoints in the time coordinate are $A'_i=-S'_i,B'_i=l'-S'_{i-q}$ tending to $A_i,B_i$ of OrderedPressure. A sample is $I/N$ and a reset step is the diagonal step beginning at a center.

On starts $C+iT+j$ for a chain with first center $C$, $-1\le i<m$, write
$$
  D_{ij}=u_{i+2}(j)-u_{i+1}(j),\qquad
  L_{ij}=u_{i+2}(j+1)-u_{i+1}(j),\qquad
       u_0=0,\quad u_{m+1}=1 .
$$
For $-R\le j\le R$ the short and long labels there are $A D_{ij},A L_{ij}$ respectively. This is the signed-interval telescope of PressureRecovery §5. The lists are disjoint because the ends of distinct chains have divergent margins and different high intervals have positive low separation. Outside them the labels remain binary, with the same values as in the unsplit array. For the short test the only potentially nonbinary rows have $-R<j\le R$.

The conjugate of the indicated start is
$$
                         I_{ij}=TC+jT+i .                         \tag{5}
$$
Its limiting phase avoids all sites and all long endpoints. Thus its long label is the fixed binary value, $A$ on high and zero on low. In particular for **all** $-R\le j\le R$ and $-1\le i<m$, the two long labels have strictly positive sum with a fixed margin. For the two outside columns use $u_1(j+1)>0$ and $1-u_m(j)>0$. For internal columns use (1) and the strictification above. Consequently a zero sum of long labels can occur only where the unsplit pair was low and no modified comparison of (5) is needed.

## 3. Choosing the correction

Apply Proposition 2 of OrderedPressure to the finite rows $-R<j\le R$, including any rows of weight zero. We use the notation $w_p,H_i,\sigma,v_i,D_i$ of its table only in this construction. The $H_i$ in the table are constants, unrelated to the short labels $H^c$. The function between jumps in gap $i$ is
$$
             \phi_i(\tau)=\sigma\tau+v_i-D_i(\tau).
$$
We can and do require $w_p<f_p$ at every row, $V_i\ge\epsilon$ on every open low cell, and
$$
                   J\sigma-\sum_i\int_{A_i}^{B_{i+1}} V_i>d+\epsilon
                                                                    \tag{6}
$$
for some fixed $\epsilon>0$. Indeed start with a strict objective margin, reduce all the finitely many row weights $w_p$ slightly and increase all the $H_i$ by a common sufficiently large multiple of that reduction. This changes the functional continuously. In particular $\sigma>0$.

The target correction $\chi$ samples $\mathcal Q\phi$ up to modifications near jumps and endpoints. We give the details to account for successive rows at equal times. Let
$$
   \nabla\chi_I=\chi_{I+1}-\chi_I,\qquad
   \nabla_Z\chi_I=\chi_{I+Z}-\chi_I,\qquad
   D_I^c=\theta'_k\mathcal G(H^c_{TI}),\qquad
                    \beta_k=\mathcal Q\sigma/e' .
$$
We will obtain, for some fixed $\eta>0$ and sufficiently large grids,
$$
 \begin{split}
   \nabla\chi_I&\ge \beta_k/N+D_I^c+\eta\mathbf1_{D_I^c\ne0}
                                 &&\text{off reset steps},\\
   \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge\eta
                             &&\text{if }Y^c_I+Y^c_{TI}=0,\\
   \beta_k-\bar L_k&>\mathcal Q Ge\,d+\eta,\qquad
   \bar L_k=\frac1N\sum_I\theta'_k(A-2H_I^c)
                                          (\chi_{I+T}-\chi_I).
 \end{split}                                                       \tag{7}
$$
The supremum and total variation of $\chi$ will be bounded, and $\chi$ will be odd. All constants here can depend on the strict comparison.

### 3.1 The internal jumps

At a jump which is not a row, $w_p\le0$ and the desired increment in addition to the linear part is nonnegative. At a row with index $j$ the desired total extra increment is $-\mathcal Q w_p$. The sum over (5) is
$$
         \sum_{i=-1}^{m-1} D_{I_{ij}}^c
               =-2\theta'_k A^2 f_j\ \longrightarrow\ -\mathcal Q f_j .
$$
Thus $-\mathcal Q w_p$ can be divided among **the actual steps** (5) with each extra increment exceeding $D_{I_{ij}}^c$ by a fixed positive margin. Put the jumps on those steps. Interior samples of this transition, from $TC+jT$ through $TC+jT+m-1$, need no horizontal test for the correction. Indeed at such a sample the outgoing conjugate pair has positive sum by §2. For the incoming pair the starting sample is $TC+(j-1)T+i-1$ with $0\le i\le m-1$, also in (5) since $j-1\ge-R$.

For every other horizontal comparison the transition can be treated as a single step beginning at $TC+jT-1$. Its midpoint is $(TC+jT-1/2)/N$ modulo one. Consider subdivision times common to neighboring gaps, in the same lift. Rows at equal times, also allowing more than one intervening gap, are necessarily from the **same chain** by regularity. Their indices $j$ advance by exactly one per gap by irrationality. If two such rows occur, all intermediate gaps have that time strictly inside them, since the two gap endpoints are nonincreasing. All intermediate rows occur too since the entire range $-R<j\le R$ is used. No time of such a row can be an endpoint in any gap by regularity.

At consecutive rows with equal time the midpoint for the next gap is the horizontal translate of the preceding midpoint **minus one grid step**. Thus the only horizontal start for which one passes the two jumps on different sides is $TC+jT-1$. Its long pair has strict margin by §2. On gaps extending this string at either end at the same time, place any non-row steps by exact horizontal translations from the nearest end of the string. For a time without rows place the non-row jumps in all gaps containing it at the same time, using a common perturbation $o(1)$ to place them between samples if necessary. These prescriptions respect the lifts. In more detail, for a specified real time the indices of the gaps containing it are consecutive and bounded in number. The rule for times shifted by an integer is obtained by shifting the indices by the corresponding multiple of $-h$. In each gap distinct times stay ordered since there are finitely many modulo one. The stated differences between samples use $z'=Z/N$, so no approximation of the step by its irrational limit is used for a sign.

For samples away from gap ends use linear part $\mathcal Q(\sigma\tau+v_i)$ and the jumps just specified. For a low step the time coordinate is unchanged. At both endpoints away from the end strips below, every comparison still needed uses the same side of each common jump, or one of the two adjacent open cells when the time approaches a jump. This gives at least $\mathcal Q\epsilon$ for the single difference $\nabla_Z\chi_I$ by (6). The diagonal increment away from the indicated steps is exactly $\beta_k/N$.

### 3.2 End strips and the mean

As in PressureRecovery §6.2, use strips of small fixed width $\delta$ next to the limiting endpoints. Choose it well below all positive separations among distinct subdivision times in the bounded range in use. In particular all row jumps are outside strips in their own gaps. In each strip replace the formula by a line of the same slope, with large negative values on the left and large positive ones on the right. Choose these constants in increasing order along each run of identical left endpoints, and likewise at right endpoints. They can be chosen bounded independently of small $\delta$ with margins larger than all middle values and all linear variations across the gaps. At an interface the increment exceeds the ordinary linear increment. Resets remain free. If the target of a low step lies in a left strip then the source is also in a left strip with the same limiting left endpoint. If the source lies in a right strip then the target is in a right strip with the same limiting right endpoint. These facts follow by monotonicity of the endpoints and the choice of width. Thus any comparison involving strips has a positive margin. In a middle-to-middle comparison, a time coinciding with an endpoint of a third gap may still have neutral steps, but they were put at the same time for the two middle gaps. The middle argument therefore applies at those times as well.

Take the odd part of the resulting correction. This preserves the diagonal bounds by reflection of the row sums and individual penalties under $I\mapsto-1-I$, and the paired horizontal bounds by $I\mapsto-I-Z$. It preserves the mean functional in (7) by $H^c_{-I-T}=H_I^c$. The bounds on variation and supremum follow from the finitely many steps and bounded slopes. In the mean one may replace $H^c$ by the binary reference and $T$ in the difference by $Z$ at cost $O(1/N)$. The reference short and long labels differ on a bounded number of indices. By the zero mean of the difference, only twice the low contribution is left. The strip error is $O(\delta)$ and the finite transitions and shifts of jump locations give $o(1)$ at fixed $\delta$. Hence
$$
              \bar L_k=\mathcal Q Ge
                        \sum_i\int_{A_i}^{B_{i+1}}V_i+O(\delta)+o(1).
$$
As $\beta_k\to\mathcal Q GeJ\sigma$, choose $\delta$ sufficiently small for (7).

### 3.3 The physical grid

Set
$$
  R_I=\theta'_k(A-2H_I^c)(\chi_{I+T}-\chi_I),\qquad
  \nabla p'_I=(R_{TI}-\bar L_k)/N^2,\qquad
                     f=f^c+\chi/N+p'
$$
with $p'$ mean zero and use zero normal retreats as in CornerScale §3. The proof of PressureRecovery §7 gives $p'$ odd with supremum and variation $O(1/N)$, and differences at $T,Z$ of order $O(1/N^2)$, using $T^2=1\bmod N$. Every long pair has fixed positive sum or sum at least $\eta/N-O(1/N^2)$ after correction. This suffices for the required increase of order $B/N^2$ in enlarged units. On the diagonals the right side of CornerScale (7) is
$$
             D_I^c+(\mathcal Q Ge\,d+R_{TI})/N+O(N^{-2}).
$$
At centers the left side dominates by order $N$. Elsewhere the new mass times $N$ is at least
$$
           D_I^c+\eta\mathbf1_{D_I^c\ne0}
                          +(\beta_k+R_{TI}-\bar L_k)/N .
$$
Multiplication by the positive coefficient $1+O(1/N)$ leaves strict margin by (7). The remaining distances have fixed slack and the reflections keep the wall conditions. The masses differ from the finite core by total absolute mass $O(1/N)$, costing $O(k/N)$ in price units. The core itself costs $o(1)$ relative to the centers by the bounded offsets and PhysicalPrices (2). Using the score formula of PressureRecovery §4 proves (2). $\square$

## 4. When a conjugate row falls on a site

We prove Theorem 2. The first inequality is OrderedPressure (2). If no orbit meets a site the second is immediate from (1), which follows from the ordinary horizontal test in ThinPressure §3. It remains to check the possible loss of (1) along a sequence of rows whose phases meet endpoints. This step uses the actual finite locations.

Use a finite truncation as in §2. For a chain consider a maximal run
$$
            y_{j+t}=X_{v+t},\qquad 0\le t<m_0 .
$$
Here $m_0$ is the number of successive sites, independent of the number of columns. The indices are successive because adding $z$ to a site gives its successor or a point strictly inside the next gap, the high length being at most $e$ and the low length at least $le$. Thus $s_{v-1}$ and $s_{v+m_0-1}$ are positive and the intermediate steps are zero. The row before the run is the beginning of high, and the last row of the run is the end of high.

Among the $m_0+1$ links from row $j-1$ through the link out of row $j+m_0-1$, **at most one** can fail (1) in the extracted list. To check this on the original grid, the conjugates of all the relevant starts in a row agree up to bounded shifts and are at distance at least $ck$ from sites and long endpoints by PhysicalPrices (1). At low conjugates their long labels tend to zero. This follows from the $O(1/k)$ primitive bound at both ends by PressureRecovery (4). Hence (1) holds there. For the high membership test use the unsplit long endpoints and the motion of the conjugate by $Z$ instead of $T$, differing by bounded steps on this fixed run. In the common coordinate around each of the successive sites the high intervals are exactly $[-S'_{i+1},-S'_i]$, with disjoint interiors for successive $i$. The test point has the **same** coordinate at every index, away from all endpoints by the preceding separation. No other high interval enters since the low lengths have a fixed margin. This proves the assertion. It applies simultaneously on any fixed finite list by extraction.

Perturb the phase of the chain slightly off all endpoints. Among these $m_0+1$ links exactly one is now high, the first or last according to the perturbation sign. The entries in the $m_0$ site rows may be changed at no limiting pressure cost. Here is the detailed interpolation. Denote the unchanged column vectors at the two exterior rows by $b,c$. For the map
$$
        (Fb)_i=\max(b_i,b_{i-1}),\qquad b_0=0 ,
$$
we have $c\ge F^{m_0}b$ entrywise. Indeed each old low link dominates this update and all links preserve the entries or increase them. This also holds after clamping the tails, since it inserts only constant zero and one rows on the two ends. Starting from $b$, use $F$ for each new low link, the identity for the high link, and increase the final vector to $c$. Hence monotonicity and (1) hold with the given exterior values. Use this operation on all runs meeting the truncated rows or their adjacent links, with the reflected lists defined by reflection. There are finitely many site meetings on any orbit by irrationality. If the truncation cuts a run one may include the finitely many additional constant rows before this interpolation. Comparisons away from these runs persist for sufficiently small perturbations, since every end of high is a site and every beginning maps to a site.

For completeness, the signed value of the new lists tends to that before perturbation. At a site the coefficient of a row is zero, and uniformly in (3) of OrderedPressure it is at most the distance in time to either adjacent end of its own gap. At the left end use $U_i\le\tau-A_i$, at the right use $J-U_{i-1}\le B_i-\tau$. Thus the changed rows contribute $o(1)$. Among the other finitely many rows a coincidence of lifted times can occur only within one orbit, since equality of times gives a phase difference in $\mathbb Z z$ modulo one. These coincidences persist under the common perturbation of that orbit. For almost every $x$ the retained lifted rows, their order and their ties in (1) of OrderedPressure are therefore unchanged for small perturbations. The finite min-cut integral converges by bounded convergence. Choose perturbations avoiding the countable forbidden set, and send the original truncation radius to infinity using absolute summability. This gives $D(S,y,u)\le D_{\rm reg}(S)$ and proves Theorem 2. $\square$

## 5. Consequence for the second phase

For the unique lowest-price list with $4\mid h$, Theorem 2 locates every positive limiting excess below the first code change either at the single maximal regular pressure of that list or on a collision between different conjugate orbits. More precisely take losses in a compact subinterval of
$$
          (0,\min(1/15,\min_{i<r}|b_i|))
$$
with $b_i$ as in DigitPrices (2). The limiting list is fixed by that result and $E(S)=0$. For $h>4$ the pressure $D_{\rm reg}(S)$ is positive. To see this, use the two-column construction of [TwoLimits §5](TwoLimits.md) on a repeated coordinate, keeping the other columns single. Its open spacing improvement is uniform in the initial conjugate phase. One can prescribe separate limiting orbits avoiding sites by the shifts in §2 above, taking the margins between different chains divergent. The comparison in TwoLimits is unchanged because the finitely many rows remain separated and the rotation net bound is uniform. OrderedPressure gives positivity.

Thus, if a sequence of global optimum scores in this range uses pressures bounded away from $D_{\rm reg}(S)$, then after extraction there must be **two distinct chains**, possibly a reflected pair, with
$$
                  y_c-y_{c'}\in\mathbb Z z\bmod1 .
$$
Coincidence with a site alone cannot be used in place of this condition. At the pressure $D_{\rm reg}(S)$ the estimates do not yet separate small changes in median positions. Leading pressure localization by itself does not exclude continuous loss.

## Integer checks

Run

~~~sh
python3 -B scripts/peak_paths/implement_rows.py
~~~

The synthetic profiles check the two direct circular mass counts, both directions of the one-step correction, and both signs of the row price. There are 26,696 entries on 72 profiles, with 22,880 partial sums, 1,968 one-step discrepancies and 144 negative long labels whose conjugates pay for them. The finite interpolation check includes 8,872 choices of endpoints, lengths and location of the missed comparison. A separate negative control places a chain near an arithmetic quarter period. There one long label and its conjugate are **both** $1/2025$ in units of $A$. The binary-conjugate rule would fail at this location. The proof uses the regularity condition for the construction and PhysicalPrices for the actual packings in §4. These checks only test identities.

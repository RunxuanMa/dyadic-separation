# A separation bound at high score, uniform in the even order

Use [EvenReturns](EvenReturns.md), including its notation and hypotheses. Write
$$
 \begin{gathered}
 E=sh-b,\quad J_0=\frac{1}{2\theta e}=\frac{2s}{E},\quad
 a=l-J_0,\quad G=2\theta A_*,\quad \mathcal Q=2\theta A_*^2,\\
 \Gamma(t)=\frac{N^2}{2B\mathcal Q}\big((\ell t)^2-u^2\big),
                 \qquad t(d)=\Gamma^{-1}(Ge\,d)
 \end{gathered}                                                    \tag{1}
$$
using the positive square root. In this note $J_0$ is a length. In particular $t(0)=t^0$, $a>0$. The order of limits is important throughout. We first fix the seed $(b,h)$ and let the exponent $j$ tend to infinity.

**Theorem 1.** For all sufficiently large even orders in (1) of EvenReturns we have the following two estimates.

1. Any sequence of packings with separation at least $t^0$ satisfying EvenReturns (2) has
$$
           \limsup\frac{\Gamma(\delta(Y))}{Ge}
               \le 1-\frac{\log h}{6000 h},                       \tag{2}
$$
where $\delta(Y)$ is its actual separation in the unit square.
2. If $a<1$, then for every $0<d<1-a$ we have
$$
 0\le F_n(t^0)-F_n(t(d)+)=O_{b,h,d}(1/k).                         \tag{3}
$$

Consequently if $a<(\log h)/(6000h)$, put
$d=1-\tfrac12(a+(\log h)/(6000h))$. For this $d$ both the closed value and the strict trace at $t(d)$ lose **order $1/k$** from the value at $t^0$. In fact
$$
 \liminf k\,[F_n(t^0)-F_n(t(d))]\ge D A_* c_1/640 .
$$
The spacings are strictly internal with $t(d)-t^0\asymp_{b,h} k^{-7}$. There are infinitely many such distinct orbits, as shown in §5. The loss theorem uses all competing packings and permits arbitrarily many atoms. It does not by itself show that any of the loss is discontinuous.

## 1. An inequality for allocating the descents

We give an estimate independent of the length of the chains and of the number of entries in their paths. There are $h$ bins. Take any number of lists. Each list has rows of $m$ levels in $[0,1]$, nondecreasing down each column. Different lists can have different $m$. There are at most $h-1$ adjacent column pairs **in total**, counting a pair once per list. In a row $u=(u_1,\ldots,u_m)$ append $u_0=0,u_{m+1}=1$ and put
$$
 f(u)=\tfrac12\left(\sum_{i=0}^m (u_{i+1}-u_i)^2-1\right).
$$
In each list choose some rows, assigning each of them to one bin. Require for each column pair that the descending open intervals $(u_{i+1},u_i)$ in the chosen rows be pairwise disjoint, with reversed or equal endpoints interpreted as empty. The load $b_v$ of bin $v$ is the sum of $f(u)^+$ in its assigned rows. Countable lists of rows are allowed.

**Lemma 2.** For $h$ sufficiently large,
$$
                      \min_v b_v\le1-\frac{\log h}{60 h}.         \tag{4}
$$

**Proof.** Write $p_i=(u_i-u_{i+1})^+$ within a row. At almost every height $t\in(0,1)$ the number of up crossings is one more than the number of down crossings. Integrating the sum of the lengths of the up steps crossing $t$, each length at most 1, gives
$$
 f(u)^+\le\sum_i(p_i+p_i^2)/2.
$$
By disjointness, $\sum_{\rm rows,i}p_i\le h-1$. Suppose every load is at least $1-\eta$, where $\eta=(\log h)/(60h)$. Then
$$
                 \sum_{\rm rows,i}p_i(1-p_i)\le2\eta h .
$$
For $0<\epsilon<1/2$ mark the bins containing a descent longer than $1-\epsilon$ and let $R(\epsilon)$ count the unmarked bins. Integrating over $\epsilon$, or just summing the shortfalls from 1 of the longest steps in each bin, gives
$$
             \int_0^{1/2} R(\epsilon)\,d\epsilon\le4\eta h .         \tag{5}
$$
Indeed in a bin of largest descent $p$ the sum of $p_i(1-p_i)$ is at least $(1-p)(1-\eta)$.

Delete from consideration for the moment the column pairs having such a long descent. There are at least $h-R(\epsilon)$ different deleted pairs. In rows assigned to unmarked bins, every deleted descent lies in the bottom or the top $\epsilon$ of $[0,1]$ by disjointness. Let $P$ be the total descent length in one such row and $P_0$ that on the remaining pairs. We claim
$$
                         f(u)^+\le P_0+\tfrac52\epsilon P.         \tag{6}
$$
For $t$ in the middle interval the sum of the lengths of the up crossings exceeds 1 by at most the number of remaining down crossings. For $t<\epsilon$, bound the last up crossing by 1. Each preceding up crossing has length at most $2\epsilon$ plus the total remaining descent length between it and the next up crossing. In fact its portion in the middle interval must be crossed downward again before the next up crossing, and only the remaining pairs can do so. The same estimate at $t>1-\epsilon$ follows by reversing and complementing. Integrating gives an upper bound $1+P_0+2\epsilon P+2\epsilon P_0$ on the sum of squared up lengths. The sum of squared down lengths is at most $P_0+\epsilon P$. This proves (6).

In the unmarked bins the sum of $P_0$ is at most $R(\epsilon)-1$. The sum of $P$ is at most $R(\epsilon)+\eta h$, since the marked bins have already used at least their loads in descent lengths. Hence
$$
                 1\le(\eta+\tfrac52\epsilon)R(\epsilon)
                                      +\tfrac52\epsilon\eta h .
$$
For $\eta\le\epsilon\le1/(5\eta h)$ this gives $R(\epsilon)\ge1/(7\epsilon)$. For large $h$ this interval lies in $(0,1/2)$. By (5),
$$
                    \log(1/(5\eta^2 h))\le28\eta h,
$$
impossible for large $h$ by the definition of $\eta$. $\square$

## 2. Continuous tests with adjustable masses

Under the hypotheses of (2) use the phases $X_i$ of EvenReturns (3), suppressing the common half-period. Set $s_i=S_{i+1}-S_i$. The gap after site $X_i$ ends at $X_{i-q}$, in circular order. In its coordinate
$$
                     y=(i+1/2)z+e\tau
$$
the gap runs from $-S_i$ to $l-S_{i-q}$ with low ending at $l-S_{i-q+1}$. The high intervals are the closed arcs from $X_i-e s_i$ to $X_i$, including singletons. We will use tests $C$ vanishing both on high and on its translate by $z$.

By EvenReturns (4),
$$
                 \operatorname{osc}_i(S_i-i/h)\le .68 .
$$
Indeed the first half has $S_i\in[.16,.34]$, the second $S_i\in[.66,.84]$. Also $q/h\to s-1$ as $h$ increases. For any bin $v\bmod h$ we can choose $R_i$ with
$$
 \begin{split}
 R_{i+h}=R_i+1,\qquad R_i-R_{i-1}=\frac{.99}h+.01\mathbf1_{i=v\bmod h},\\
                      S_{i-q+2}<R_i<S_{i-1}.
 \end{split}                                                       \tag{7}
$$
Indeed for $R_i=i/h+$ constant, the allowable constants have common interval length at least $(q-3)/h-.68>.03$ for large $h$. The changes to the increments cost at most $.01$ in oscillation. Put
$$
 U_i(\tau)=\min(J_0,\max(0,\tau+R_i)),\quad
 w(y)=G U_i'(\tau),\quad C(y)=Ge(U_i(\tau)-U_{i-1}(\tau)).
$$
These are the tests of [NineTests §1](NineTests.md) with $h,q$ in place of $9,5$ and a shifted origin. We record all the properties used here:
$$
 \begin{gathered}
    0\le w\le G,\qquad w=0\text{ on high a.e.},\quad
    C'=w-w(\cdot-z),\qquad \int C=1,\\
     0\le C(y)\le Ge(R_i-R_{i-1})\text{ on gap }i,\qquad
     C=0\text{ on high and high}+z .
 \end{gathered}                                                    \tag{8}
$$
In fact $U_i$ reaches $J_0$ by the low endpoint by (7) and $l>J_0$. The difference is zero for $\tau\le-S_{i-1}$ and $\tau\ge l-S_{i-q+1}$, using both bounds in (7). These cover the image of high at the beginning of a gap and high at its end. Shifting back by $z$ on the rest keeps $\tau$ and uses index $i-1$. On the initial portion before $\tau=-S_{i-1}$ the preimage is high. This proves the derivative identity and continuity across sites. Extending the difference in each gap by zero to the whole line and integrating gives $Ge^2 J_0\sum_{i\bmod h}(R_i-R_{i-1})=1$. With a common half-period shift translate the whole test by that shift.

## 3. Applying the tests to actual packings

For clarity we derive the required inequality in the notation of [StrictLinks](StrictLinks.md) and [Endpoint §1](Endpoint.md). Take a subsequence with the hypotheses of (2) and a limit of $\Gamma$, bounded by StrictLinks (1). Join consecutive medians where their difference is $Q+O(1)$ and take all the other margins to diverge by extraction. Since the total margin grows like $Ne$, at least one link is missing. Shift by bounded steps to make each chain exact with step $Q$. At a chain of length $m$ starting at $c'$ take the $m$ cumulative positive mass fractions strictly before offset $j$ in the respective columns and pass to limits $u_i(j)$ for each integer $j$. They are nondecreasing, with summable tails at both ends. Set
$$
               y_j=\lim (T c'/N\bmod1)+jz\bmod1.
$$
Use all chains separately, including reflected chains. For each of the tests in (8),
$$
              \lim\Gamma\le\sum_{\rm chains}\sum_j C(y_j) f(u(j)).
                                                                    \tag{9}
$$
Moreover at any $j$ where this coefficient can be positive for some choice in (7), we have $u_{i+1}(j+1)\ge u_i(j)$ for every adjacent pair.

Here are the details. With $x,H,Y$ denoting the grid arrays of StrictLinks (and $Y$ in this paragraph the long label), the $m+1$ short labels at $c'+iQ+j$, $-1\le i<m$, converge to $A_*$ times the successive differences of the augmented vector $(0,u_1(j),\ldots,u_m(j),1)$. This is the telescope of $x_{I+Q}-x_I$ at the cuts, starting on the low side, with the final high label $A_*$. The outer margins diverge even if their phase lengths tend to zero. The conjugates all have limiting phase $y_j$ since $T^2=1\bmod N$. For the internal long labels the corresponding differences are $u_{i+1}(j+1)-u_i(j)$. When $C(y_j)>0$ the conjugate is off the closed high set, so its long label tends to zero. The starts are ordinary because physical medians avoid walls. The comparison in CornerScale (7) gives the stated order.

To check (9), subtract the mean-zero reference primitive placing mass $A$ at each adjusted center, and call the difference $b_I$. We have $\sum|b_I|=O(1)$ by the bounded first moments, the $O(1/N)$ mass errors and normalization. On compact subarcs away from sites, $Nb_I$ has bounded supremum and variation by the same estimates. Extract local $L^1$ limits $b_\infty$, integrable by the sum bound. Off the cuts, $N$ times the short or long label error converges locally in $L^1$ to $V=b_\infty(\cdot+z)-b_\infty$, with $\int V=0$. On low, $V\ge0$ a.e. by the horizontal comparison on pairs of compact low subsets, as in Endpoint §1. Namely the empirical phases $(I/N,TI/N)$ are jointly uniform by geometric sums and irrationality. The $L^1$ limits may be used on either coordinate since the marginals are uniform grids. The exceptional wall fraction tends to zero, and after multiplication by $N$ the quadratic error on low pairs tends to zero. Thus $V(x)+V(x')\ge0$ for almost every low pair.

Test the diagonal inequality of CornerScale (7) with $C$ cut off within distance $\epsilon$ of the sites. The error of division by $d_I=1+O(1/N)$ on the right tends to zero by StrictLinks (1). On the left, the reference masses are cut out, so summation by parts followed by removal of the cutoff gives $-\int C'b_\infty=\int wV$. The cutoff derivatives times $C$ are bounded uniformly since $C$ is Lipschitz and vanishes at each site. On the right the constant term tends to $\mathcal Q\lim\Gamma$. Off the cuts the dispersed part of the penalty converges, after exhaustion, to
$$
    \theta A_*\int(2\mathbf1_{\rm low}-1)V
                    =G\int_{\rm low}V\ge\int wV.
$$
Here one uses the binary reference, local $L^1$ convergence and the same two-coordinate equidistribution, with final mean of $C$ equal to 1. In the cut neighborhoods retain the offsets $|j|\le R$ of all chains. The short-label lists are disjoint for large grids. All remaining negative penalties there cost $O(\epsilon+1/R)$ in neighborhoods of radius $\epsilon$, by the upper bound and the finite endpoint sum for the negative part in StrictLinks §2 (4), with scale $O(1/N)$ from (1), and the bounded first moments (take $R$ larger than the bounded offsets in that estimate). The spatial cutoff may have a separate radius, sent to zero after the grid limit. On each retained list the penalty including $\theta$ sums to $-\mathcal Q f(u(j))$, by the augmented vector above. Sending the radii to zero and then $R$ to infinity gives (9). This argument works also with coincident limiting cuts.

Assign each row that can contribute for any one of the tests to the bin of its gap. At a site all coefficients vanish. For these rows the just-proved order and monotonicity down the columns give exactly the disjointness condition of Lemma 2. There are at most $h-1$ adjacent pairs overall. Taking $v$ of minimum load in (7) gives
$$
       \lim\frac{\Gamma}{Ge}
             \le .99\frac{\sum b_i}{h}+.01\min b_i
             \le 1-\frac{\log h}{6000h},
$$
by Lemma 2 and $\sum b_i\le h-1$. This proves (2).

## 4. Packings above the reference

Suppose $0<d<1-a$. For large $h$, $q$ is odd, $q>h/2$ and $(q+1)/2\le r-1$. We use a pair of reflected chains of $r$ masses each, and use only the first $(q+1)/2$ negative starts on each. The construction leaves the other negative starts available. We include details since using all the negative starts with the same weights would change the low-interval calculation.

Use $z'=Z/N,\ e'=hz'-p,\ l'=(c-qz')/e'$. Choose a small fixed closed interval of positive length inside $(0,\min(.1,1-a-d))$. Take the first-half centers and their mass reflections at
$$
          m_i=c'-1+iZ,\qquad -1-m_i,\qquad 0\le i<r .
$$
Choose $c'$ so that $(c'-1/2)/N=z'/2-e'x/2\bmod1$ with $x$ in the chosen interval. Then the midpoint phases are
$$
       X_i'=(i+1/2)z'-e' S_i,\qquad
        S_i=\begin{cases}x/2&0\le i<r,\\1-x/2&r\le i<h,\end{cases}
       \qquad S_{i+h}=S_i+1 .
$$
Take also the angle condition
$$
      (Tc'+1/2)/N=(r+1/2)z'+e' w\bmod1,\qquad .40\le w\le .50 .     \tag{10}
$$
Both choices can be made within bounded shifts of **any** first median of an optimizer at $t^0$. First take bounded horizontal steps for $x$, aiming for a smaller interval. Then take bounded diagonal steps for (10), using irrationality and $T^2=1\bmod N$. Each step in the second choice changes the first phase by $1/N$. All new first-half indices thus have primitive values within $O(1)$ of every old first-half value by EvenReturns §§2–3, taking the common half-period shift there if necessary. This comparison is uniform by subsequence extraction. Here and below constants may depend on $b,h,d$.

Use the signed-interval prescription of CornerScale §3 for a reference $f^0$ with mass $A$ at each center, symmetric under mass reflection. The long labels $Y^0_I$ are $0,A$, sampling the high indicators of $X_i'$ with step $z'$ at $I/N$. Indeed the integer lengths for that step are zero on the links and positive on the other two starts, with endpoints at half steps. For integer centers the signed-interval rule for the long labels follows also by adding $x^0_{I+Q}$ to the short ones, increasing each interval length by one. The short labels $H^0_I$ are $0,A$ except for $-A$ at
$$
                    I=c'+iZ,\quad -c'-iZ-Q,\qquad 0\le i<r-1.
$$
These follow by subtracting $x^0_{I+Q}$, since on either positive-length transition the predecessor lies in high.

### The corrective primitive

Take a constant $W$ strictly between zero and $\mathcal Q$ sufficiently close to $\mathcal Q$. In gaps $r,\ldots,r+q-1$ put a measure $\nu$ of total mass $W$ **per gap**. Its atoms are the conjugate midpoint phases $(TI+1/2)/N$ from the first $(q+1)/2$ negative starts above and their reflections. Use weight $W$ except at the last index of this selection where both weights are $W/2$. In fact the direct atoms have coordinates $\tau=w$ on consecutive labels starting at $r$. Reflection pairs these labels in reverse with the last ones, with $\tau=l'-1-w$. This follows from $qz'=c-l'e'$ and $hz'=p+e'$. There is one common middle label. These points have uniform margins in
$$
                        -S_{i-1}<\tau<l'-S_{i-q+1}.
$$
Indeed in these lifts $S_{i-1}\ge0$, $S_{i-q+1}\le1$. Since $w<l'-1-w$, the cumulative function in each occupied gap dominates the one in the next occupied gap in their common coordinate.

Take a small constant $\eta>0$ and $\beta=(W+h\eta)/e'$. Make a periodic function $\phi$ of slope $\beta$ between sites and atoms, with downward jumps $\nu$ and resets at sites. Prescribe its right-hand values $V_i$ at the sites by
$$
          V_{i+1}-V_i+\beta e's_i=W\mathbf1_{i=r-1\bmod h}+\eta ,
                   \qquad s_i=S_{i+1}-S_i .
$$
The equations are consistent since $\sum s_i=1$. In gap $i$ write $B_i(\tau)$ for the cumulative of $\nu$ there, with $B_{i+h}(\tau)=B_i(\tau+1)$. On low the image under $z'$ is in gap $i+1$ with the same $\tau$. The difference $R^Z=\phi(\cdot+z')-\phi$ is
$$
                \eta+W\mathbf1_{i=r-1\bmod h}
                                  +B_i(\tau)-B_{i+1}(\tau)\ge\eta .
$$
The integral on low satisfies
$$
 \begin{split}
 \int_{\rm low}R^Z
   &=We'\left(l'+S_{r-1}-S_{r-q}
                            -\sum_{i=r}^{r+q-1}s_{i-q}\right)+O_h(\eta)\\
   &=We'(l'-1+x)+O_h(\eta).
 \end{split}                                                       \tag{11}
$$
In fact the upper endpoints for the two integrals involving a given atom in gap $i$ differ by $-s_{i-q}$, and the atom is above both lower endpoints and below both upper endpoints. This gives the sum in (11). Replace $\phi$ by its odd part. Low is invariant under $y\mapsto-y-z'$, so the inequality and integral are preserved. The measure $\nu$ is preserved, and the other jumps are only at site midpoints.

### Lengths

For completeness take samples $\phi_I=\phi(I/N)$, $R_I^T=\phi_{I+Q}-\phi_I$, and put
$$
 L_I=\theta_k'(A-2H_I^0) R_I^T,\qquad
 \bar L=\frac1N\sum_I L_I,\qquad
 p'_{I+1}-p'_I=(L_{TI}-\bar L)/N^2 .
$$
Take $p'$ of mean zero, hence odd by short-start reflection. The arrays $\phi,L$ have bounded supremum and variation. Thus $\|p'\|_\infty=O(1/N)$ and its $Q,Z$ differences are $O(1/N^2)$: the $Q$ difference has mean zero and variation bounded by that of $L$ divided by $N^2$, using $T^2=1\bmod N$. Moreover
$$
              \bar L=GWe(l-1+x)+O_{b,h}(\eta)+o(1)
$$
by (11). Here one can replace $R^T$ by the long difference and $H^0$ by $Y^0$ at bounded total error. The long difference has mean zero and its product with the low indicator is sampled with bounded variation.

Use $f=f^0+\phi/N+p'$ in the exact displacement of CornerScale §3 with zero normal retreats. At every zero long label the correction is at least $\eta/N-O(1/N^2)$. This suffices even for the increased spacing $t(d)$ since its increase in enlarged units is $O(B/N^2)$. On a diagonal the right side of CornerScale (7) is
$$
        \theta_k' H_{TI}^0(A-H_{TI}^0)
                +(\mathcal Q Ge\,d+L_{TI})/N+O(1/N^2).
$$
At each mass the left side is positive of order $N$. At conjugates of negative short starts outside the masses the leading term on the right is $-\mathcal Q+O(1/N)$, and the left side is at least $-W-O(1/N)$. At every remaining index the first term on the right vanishes, and the left side is
$(\beta+L_{TI}-\bar L)/N+O(1/N^2)$ because the sample interval crosses no jump. By $GeJ_0=1/e$,
$$
            \beta-\bar L=WGe(1-a-x)+O_{b,h}(\eta)+o(1).
$$
Taking first $W$ close enough and then $\eta$ small gives strict margin over $\mathcal Q Ge\,d$, uniformly on the chosen interval for $x$. All other distances have fixed margin and the wall conditions hold. These are strictly feasible competitors.

The total absolute change of the masses from the reference is $O(1/N)$ by variation of $\phi$ and the differences of $p'$. The linear score formula of EvenReturns §2, or FourOrbits (3), now gives (3) by the bounded primitive comparisons following (10). This finishes Theorem 1.

## 5. An infinite family and its limits

For instance take the orders specified by
$$
           (b+3)+s(h+1)=(4+3s)(2+s)^{2m},
                      \qquad m\to\infty .
$$
The shifted norm $3(h+1)^2-(b+3)^2$ is 11. At $m=1$ we have $(b,h)=(61,36)$. Any common divisor divides $11+6=17$. Modulo 17 the shifted coordinates at $m=0,\ldots,8$ run through
$$
 (4,3),(13,3),(8,5),(14,16),(1,15),(0,7),(16,15),(3,16),(9,5)
$$
and then return to $(4,3)$ by $(x,y)\mapsto(7x+12y,4x+7y)$. They avoid $(3,1)$, proving coprimality. The square unit is the identity modulo 2, so $b$ is odd and $h$ even. Also
$$
          E=3-s+\frac{11}{b+3+s(h+1)},\qquad
                      a=l\,\frac{E-(3-s)}{E}=O(1/h).
$$
Eventually all strip conditions hold and $0<a<(\log h)/(6000h)$. As $h$ increases the norms $D=(b+sh)E$ become arbitrarily large, so this supplies infinitely many different orbits. More generally the argument works with any primitive even orders tending to infinity and with positive shifted norms $o(\log h)$.

[The integer verifier](../../scripts/peak_paths/even_returns.py) checks the three improvement margins in EvenReturns §5, the cycle modulo 17, and the construction on 30 grids of orders 28, 36, 64, 118 and 514. It reconstructs the labels by direct window counts and checks both coefficients of the horizontal correction throughout 28,422 cut intervals, including its integral on low. The sample orders test identities and are not asserted to meet the large-order inequality between $a$ and $(\log h)/(6000h)$.

This is a separation of two score ranges on every sufficiently large term of each of those orbits. The plateaus of the limiting mass problem alone cannot give (2)–(3). At the reference spacing there may already be several linked chains. The estimate does not count the connected components of the optimal-value graph between the two spacings. In particular it supplies no new term in a lower bound for the number of populations with genuine jumps. The outstanding issue in this argument is to bound how much of a loss of size $1/k$ can be taken by continuous changes and tied branch switches.

# Extra rows in a positive proportion of primitive orbits

We extend the separation and score comparison of [ThinPressure](ThinPressure.md). The new point is that in a short list of **two** columns we can use **six** profitable rows, including the horizontal tests at all five internal transitions. The construction works in addition to two long chains. On the opposite side we obtain a cost proportional to the order in the discrete primitive, by moving many medians at once.

## 1. Statement

Use the ordinary primitive even orders of [EvenReturns (1)](EvenReturns.md), and [ThinPressure (1)](ThinPressure.md) for the separation variable. In particular
$$
\begin{gathered}
 s=\sqrt3,\quad l=1+s,\quad h=2r,\quad q=b-h,\quad E=sh-b,\quad
 D=3h^2-b^2,\quad e=1/(b+sh),\quad A_*=1/e,\\
 a=l-2s/E,\quad
 M+sk=(b+sh)(2+s)^j,\quad n=(M+1)(k+1)/2,\\
 G=2\theta A_*,\quad \mathcal Q=2\theta A_*^2,\qquad
 t(d)=\ell^{-1}\sqrt{u^2+2B\mathcal Q Ge\,d/N^2},\qquad t(0)=t^0 .
\end{gathered}
$$

**Theorem 1.** For every sufficiently large order $h$ in this class the following hold, taking $j\to\infty$ for each fixed $(b,h)$.

* For $a<1$ and $0<d<1.0008(1-a)$,
$$
                  F_n(t^0)-F_n(t(d)+)=O_{b,h,d}(1/k).             \tag{1}
$$
* For $0<a<1/1500$ we have absolute constants in
$$
 \begin{split}
  \frac{c_1}{800}
   &\le\liminf\frac{k\,[F_n(t^0)-F_n(t(1))]}{hD A_*}\\
   &\le\limsup\frac{k\,[F_n(t^0)-F_n(t(1)+)]}{hD A_*}\le C .
 \end{split}                                                       \tag{2}
$$
Here $c_1>0$ is the gradient constant of EvenReturns. Thus the loss across two internal spacings at distance $\asymp_{b,h}k^{-7}$ is comparable to $h^3/k$. In this second statement the constants of comparison can be chosen independently of the orbit, with **no** uniform assertion on the first eligible exponent.

Among all primitive orbits of norm at most $Y$, those in the second assertion have limiting proportion
$$
           \frac{\log(l/(l-1/1500))}{3\log(2+s)}>0 .               \tag{3}
$$
Indeed the interval on $E$ is $(3-s,2s/(l-1/1500))$. Apply [AllLevels, Theorem 3](AllLevels.md) with the primitive residue pair $(1,0)$ modulo two. Omitting bounded orders changes the count by $O(1)$.

These comparisons use actual packings at each population, with the global optimum at both ends of the closed comparison. The statistic in (3) counts **orbits with a proved loss**. The continuous part of the loss is still unknown.

## 2. Lower bound for the loss

Take a sequence with $\delta(Y)\ge t(1)$ and $k[F_n(t^0)-S(Y)]$ bounded above for the fixed seed. We may do so when proving the liminf bound. Apply EvenReturns §§2–4. Their proof through (9) works for any fixed bound in place of (2) there. Indeed the mass gap, moments, absence of wall medians and cost formula there use only convergence of the score to the limiting upper value. The comparisons giving $w_m=o(1)$ need only a bounded improvement budget. Thus, after symmetry and extraction, we have
$$
 X_i=(i+1/2)z-eS_i,\quad S_{-1-i}=-S_i,\quad S_{i+h}=S_i+1,\qquad
                  0\le x_0\le\cdots\le x_{r-1}\le1,\quad x_i=2S_i
$$
in the first half, up to a common half-period of the sites. Write $\Gamma$ for the actual separation variable as in ThinPressure (1).

If $\operatorname{osc}(S_i-i/h)<(q-3)/h$, choose $R_i=i/h+\text{constant}$ with $S_{i-q+2}<R_i<S_{i-1}$ as in ThinPressure (7). The tests there use only these strict inequalities and positivity of the increments of the lift (here all increments are $1/h$). More explicitly the two clipped ramps on gap $i$ differ by at most $1/h$, and vanish in difference on high and high translated by $z$. Thus (8)–(9) of that note give
$$
                  \limsup\Gamma/(Ge)\le(h-1)/h.
$$
In fact there are at most $h-1$ adjacent column pairs in the chains, the positive row costs are bounded by total descent length and the charged descents at each pair have disjoint interiors. This contradicts $\Gamma\ge Ge$. The proof of the test inequality in that note uses the same moment bounds and wall avoidance as above. The numerical restriction (4) of EvenReturns was used only to produce ramps, now available under the oscillation assumption.

By reflection of $S_i-(i+1/2)/h$, we therefore have
$$
         \max_{0\le i<r}|x_i-(2i+1)/h|\ge (q-3)/h>.72
$$
for large $h$. If the extremum is positive in sign there is an index with $(2i+1)/h<.28$ and $x_i>.72$, so at least $.70r$ entries are above $.72$. In the other case at least $.70r$ are below $.28$. Apply the improvements of EvenReturns §5 to all these entries, and sort the whole list. Each saves at least $.12c_1-o(1)$ in the first-half primitive. Sorting cannot increase the sum to leading order. The bounded diagonal adjustments there give an entire-atom competitor at $t^0$. By EvenReturns (5) we have
$$
 \liminf k\,[F_n(t^0)-S(Y)]
       \ge \frac{D A_* c_1}{32}\cdot .70r\cdot .12
       \ge hD A_*c_1/800 .
$$
This proves the claimed lower bound.

## 3. Sites and their costs

For (1) choose a closed interval of positive length inside
$$
                (0,\min(.1,1-a-d/1.0008)).
$$
In (2) always take $[3/10^5,5/10^5]$. Put $Z=T+1$, $z'=Z/N$, $e'=hz'-p$, $l'=(c-qz')/e'$ in the notation of EvenReturns. Write $n_0=(q+1)/2$ and $g_0=\lceil n_0/6\rceil$. We need
$$
                         n_0+1+2g_0\le r ,
$$
which holds for large $h$ since $(4/3)(s-1)<1$. Use $r$ first-half centers as follows.

1. The first $n_0+1$ are $c'-1+iZ$ for $0\le i\le n_0$. Take $c'$ so that $(c'-1/2)/N=z'/2-e'x/2$ modulo one with $x$ inside the chosen interval, and
$$
             (Tc'+1/2)/N=(r+1/2)z'+e'w,\qquad .40<w<.50
$$
modulo one.
2. Next use $g_0$ pairs $m,m+T$ with possibly different $m$. For pair $v$, $0\le v<g_0$, prescribe
$$
        (Tm+1/2)/N=(r+6v+1/2)z'+e'w_v\pmod1 .
$$
Require the $w_v$ to be in successive disjoint closed subintervals of positive length inside $(.40,.50)$, with strictly positive margins between them.
3. Use the remaining places for single centers. Between successive groups (including singles) take advances $T-d_i$ with $d_i>50$ bounded independently of the grid. Complete the list by reflection in reverse order, $m\mapsto-1-m$.

All the coordinates in the first half agree with $x$ up to $O_{b,h,d}(1/N)$ in the finite version of EvenReturns (6) with $e'$ in place of $e$. The angle choices in 1–2 are possible by bounded diagonal changes from translates by $Z$. For 2 start each new pair at an advance $T-51$ from the previous group and make further bounded negative diagonal shifts by irrationality, prescribing the conjugate angle. For 1 take a bounded diagonal shift after first aiming in a smaller interval for $x$, as detailed next. All angle conditions are modulo one. A common half-period can be removed as in EvenReturns since $T$ is odd.

We explain why the **total** cost is bounded by a constant times $h$ in first-half primitive units in (2). Use medians $m_i$ of an optimizer at $t^0$. In units $P/c_1$, transport from $i$ to 0 by $-iZ$, at cost $-B_i+4ei x_i+o(1)$ by EvenReturns §5. Choose the cheapest result, with ties immaterial. At 0 apply boundedly many returns of EvenReturns (9) to reach the smaller target interval. In (2) the number of returns needed is bounded by an absolute constant by compactness and irrationality of $\rho=2s-3$. The cost per return is bounded absolutely since $he<.34$. The finite changes involved for the fixed seed can all be used, including the one-sided choices at breaks as in EvenReturns. Copy the resulting index to every position by adding $iZ$. The costs are $B_i-4ei x+o(1)$. The terms $B_i$ cancel in the bound from using the least source versus the average. Since $ei$ is bounded, the total cost is $O(h)+o(1)$. The diagonal changes above cost $o(1)$ in total at fixed order, as all physical centers approach minimizers. The same argument gives $O_{b,h,d}(1)$ for (1).

## 4. Six rows from each pair

Use [CornerScale §3](CornerScale.md) for the odd primitive $f^0$ with mass $A$ at each site, now modified as follows. For each pair $m,m+T$ take fractions $U_j,V_j$ of their masses **strictly before** offset $j$ in steps of $P=1$. Use this table, in units of $1/10000$:
$$
\begin{array}{c|rrrrrr}
 j&0&1&2&3&4&5\\\hline
 10000 U_j&300&1890&4995&8109&9699&10000\\
 10000 V_j&0&301&1891&5005&8110&9700
\end{array}
$$
Take both zero below the table and both one above it. Reflect the masses at the opposite pairs. All original centers still have positive mass at offset zero.

The integer long lengths $Z-(m_{i+1}-m_i)$ of the unsplit sites are nonnegative. Use their midpoint phases
$$
         X'_i=(m_i+1/2)/N=(i+1/2)z'-e'S_i,\qquad S_{i+h}=S_i+1,
$$
where $m_i$ now denotes the chosen center of index $i$. Thus $s_i=S_{i+1}-S_i\ge0$, $\sum s_i=1$, and $s_{r-1}=1-x+O(1/N)$. The unsplit long labels are $0,A$ with these lengths as in ThinPressure §4. The only negative unsplit short labels are $-A$ at $c'+iZ$ for $0\le i<n_0$ and their short reflections $I\mapsto-I-T$.

At the split pairs apply the window telescope of [TwoLimits §5](TwoLimits.md). At starts $m+iT+j$ for $i=-1,0,1$, the short and long labels divided by $A$ are respectively
$$
  D_{j,i}:\quad U_j,\quad V_j-U_j,\quad1-V_j,
     \qquad U_{j+1},\quad V_{j+1}-U_j,\quad1-V_j .
$$
These are the formulas around the transitions, using $-1\le j\le 6$ to include both ends. The changes involve no other starts except reflected ones. Indeed each of the two exterior transitions is separated from the other end of its high interval by more than 50 steps, and different high intervals have a fixed positive low margin in phase units. The new long labels are nonnegative, and **no old positive long label becomes zero**, by inspection of the three entries at the old positive starts. For example the middle old label is positive exactly at $j=0$, and $V_1>U_0$. Write $H^0,Y^0$ for the resulting short and long arrays.

Set $D'_{j,i}=D_{j,i}(1-D_{j,i})$. Each of the six rows satisfies
$$
   -\tfrac12\sum_i D'_{j,i}=U_j^2+V_j^2-U_j V_j-V_j\ge .00083811 .
$$
Take $b_{j,\pm1}=D'_{j,\pm1}+.00001$ for positive outer entries $D'_{j,\pm1}$ and zero otherwise. Set $b_{j,0}=-b_{j,-1}-b_{j,1}$. Then
$$
                     b_{j,0}-D'_{j,0}>.00164 .
$$
Define a primitive with finite support on conjugate rows by
$$
      \psi_{Tm+jT+i+1}-\psi_{Tm+jT+i}=\theta'_k A^2 b_{j,i}
                    \qquad(-1\le i\le1),
$$
zero on the two exterior endpoints, with odd reflection. Rows of derivatives are disjoint by the disjoint short starts, and the row sums are zero. The only possible positive value is at $Tm+jT$, with $U_j<1$ and hence $V_{j+1}>U_j$. The only possible negative value is at $Tm+jT+1$ with $V_j>0$ and hence $V_j>U_{j-1}$. Consequently each positive value has positive conjugate outgoing long label and each negative value has positive conjugate incoming long label. This property survives reflection, so
$$
             \psi_{I+Z}-\psi_I\ge0\quad\text{if }Y^0_{TI}=0 .     \tag{4}
$$

## 5. Two simultaneous sets of downward jumps

We now build the second primitive of ThinPressure §4. Take $0<W<\mathcal Q$ sufficiently close to $\mathcal Q$, $W_2=.0008\mathcal Q$ and $W'=W+W_2$. In each gap with index $r,\ldots,r+q-1$ put mass $W'$ in two parts, at midpoints $(J+1/2)/N$ as follows.

* For the first part take $J=T(c'+iZ)$ for $0\le i<n_0$.
* For the second take $J=Tm+jT$ for $i=6v+j<n_0$ in pair $v$ and $0\le j\le5$.

In each list add the reflected points $-1-J$. Weights are respectively $W,W_2$, with **half** weights for $i=n_0-1$ and its reflection. The two direct points for $i$ have gap index $r+i$ and coordinates $\tau=w,w_v-j/(Ne')$, respectively, in $y=(r+i+1/2)z'+e'\tau$. The reflected gap has index $r+q-1-i$, with coordinate $l'-1-\tau$. These follow from $TZ=Z\bmod N$, $T=Z-1$, and the two relations defining $e',l'$. The midpoint margins of ThinPressure §4 hold uniformly since $S_{i-1}\ge0$ and $S_{i-q+1}\le1$ there. In particular these points are strictly away from all sites.

Use the sum of these measures as $\nu$. Build $\phi$ with slope $\beta=(W'+h\eta)/e'$ between jumps, downward jumps $\nu$, and right values at the unsplit sites given by
$$
           V^*_{i+1}-V^*_i+\beta e's_i=W'{\bf1}_{i=r-1\bmod h}+\eta ,
$$
where $\eta>0$ is small. Take the odd part after this operation. As in ThinPressure (11), before taking the odd part the difference on unsplit low at step $z'$ equals
$$
             \eta+W'{\bf1}_{i=r-1\bmod h}
                       +B_i(\tau)-B_{i+1}(\tau),
$$
where $B_i$ denotes the cumulative of $\nu$ on the gap. The first set of weights causes no adverse sign. For the second, successive direct coordinates increase strictly between groups. Within a pair they decrease by **exactly one grid step**. Away from these decreases and their reflections the cumulatives have the required ordering, including the half weights in the middle gap since the reflected coordinates exceed all direct ones. At a decrease the only affected grid start is $I=Tm+jT$ with $j<5$, by the midpoint convention. At this start $Y^0_{TI}=A(V_{j+1}-U_j)>0$. The same conclusion holds on horizontal reflection $I\mapsto-I-Z$, which commutes with conjugation. Thus, also after taking the odd part and using (4),
$$
  (\phi+\psi)_{I+Z}-(\phi+\psi)_I\ge\eta
               \quad\text{when }Y^0_I=Y^0_{TI}=0 .                \tag{5}
$$
Here $\phi_I=\phi(I/N)$. The integral on unsplit low uses only the weights per gap, by the endpoint calculation of ThinPressure (11). More explicitly it is
$$
 \int_{\rm low}(\phi(y+z')-\phi(y))\,dy
    = W'e'(l'+S_{r-1}-S_{r-q}-\sum_{i=r}^{r+q-1}s_{i-q})
                   +O_h(\eta)=W'e'(l'-s_{r-1})+O_h(\eta).
$$

## 6. Feasibility

Take $\chi=\phi+\psi$ on the grid,
$$
  L_I=\theta'_k(A-2H^0_I)(\chi_{I+T}-\chi_I),\quad
  \bar L=N^{-1}\sum_I L_I,\quad
  p'_{I+1}-p'_I=(L_{TI}-\bar L)/N^2 .
$$
Choose $p'$ of mean zero, hence odd. All arrays entering $L$ have bounded supremum and variation for the fixed seed. Thus $p'=O(1/N)$ with $T,Z$ differences $O(1/N^2)$, as in ThinPressure §4. The localized changes to the reference labels and the finite support of $\psi$ cost $O(1/N)$ in the mean. Consequently
$$
    \bar L=G W'e(l-1+x)+O_{b,h}(\eta)+o(1),\qquad
    \beta-\bar L=W'Ge(1-a-x)+O_{b,h}(\eta)+o(1).
$$
Choose $W$ sufficiently close to $\mathcal Q$ and then $\eta$ sufficiently small that the last expression exceeds $\mathcal Q Ge\,d$ by a fixed positive margin.

Use $f^0+\chi/N+p'$ with zero normal retreats in CornerScale (7). The horizontal test follows from (5) and the fixed margins whenever either long label is positive. On the diagonal the right side is
$$
       \theta'_k H^0_{TI}(A-H^0_{TI})
                   +(\mathcal Q Ge\,d+L_{TI})/N+O(1/N^2).
$$
At reference masses the left side is positive of order $N$. Away from them no site reset is crossed. At the first set of negative starts after conjugation the available margin at leading order is at least $\mathcal Q-W+o(1)$. At every nonbinary row of a pair the difference at leading order is at least
$$
          \theta'_k A^2(b_{j,i}-D'_{j,i})-W_2{\bf1}_{i=0} .
$$
For nonbinary exterior entries this is strictly positive. At the middle entry it is at least $(.00082-.0008)\mathcal Q+o(1)$. At a binary exterior entry the derivative of $\psi$ is zero. At all remaining binary entries away from masses the left side is $(\beta+L_{TI}-\bar L)/N+O(1/N^2)$, sufficient by the preceding choice. This checks every diagonal, including any unused rows of the last pair. All other distances have fixed margin. The resulting packing has spacing strictly greater than $t(d)$.

The correction changes the mass list in total absolute value by $O(1/N)$, costing $o(1)$ in the primitive. The splitting cost is also $o(1)$ by bounded diagonal shifts. Use the placement cost of §3 and EvenReturns (5), with equality to its error on the constructed packing. This proves (1) and the upper bound in (2). $\square$

The [integer check](../../scripts/peak_paths/extra_rows.py) reconstructs the actual finite windows from the mass increments, checks the six inequalities, and tests the two measures and the slope correction separately. It verifies 361,268 cut intervals in eight grids of orders $514,820,932,12994$, including all 18,612 exceptional horizontal starts. The large-grid proof uses no numerical cutoff.

By [TwoLimits (3)](TwoLimits.md) deleting a sufficiently short initial subinterval from the comparison in (2) leaves its order unchanged. The unresolved step for counting genuine jumps in this argument is to control the continuous variation over the rest of the interval, allowing tied changes of the maximizing packing.

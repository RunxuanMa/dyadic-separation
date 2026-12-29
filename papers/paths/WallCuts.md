# Wall cuts and the two end charges

Use the small-loss setting and the refined finite laws of [PairedTests §§1–2](PairedTests.md), including $4\mid h$, $h>4$, and both the closed and strict comparisons of [PricedRows (1)](PricedRows.md). We give a second upper table whose error is $O((\log k)^2/N)$ even when **all** minimizing tests concentrate. Its difference from the usual signed table is determined by the first and last times alone at each height. In particular the upper error relative to the usual table is always $O(1/k)$.

## 1. Two tables

Take the actual finite angles and averaged sites $S=S^k$ of [GridPressure §1](GridPressure.md). Write $d=\Gamma(t)/(Ge)$ and $d_Y=\Gamma(\delta(Y))/(Ge)$ as in [UnitDensity](UnitDensity.md), so $d\le d_Y$. Use
$$
  z'=Z/N,\quad e'=hz'-p_0,\quad E'=Ne',\quad O_i=(i+1/2)Z,
           \qquad b_k=(\log k)^2/N .
$$
We remove the common half period as in GridPressure. In the coordinates of [OrderedPressure §1](OrderedPressure.md) the gap and its low part in slot $i$ are
$$
  (A_i,B_i)=(-S_i,l-S_{i-q}),\qquad (A_i,B_{i+1}).
$$
The lift $(i+h,\tau-1)$ identifies the same point. Use all the distinct time marks, repeated by integer translations, including rows of zero weight, with the fixed support radius of PairedTests. At time $\tau$ write $f_i(\tau)$ for the weight in slot $i$, taking zero for absence and adding weights on coincidence. The weights can have either sign.

For height $x$ let $p(x)=\max\{i:S_i\le x\}$. Use
$$
   P=p(x)+1,\qquad R=p(x+a)+q,\qquad a=l-J,\qquad
       -x=t_{P-1}\le t_P\le\cdots\le t_R=J-x .
$$
Here $R$ is an end index, distinct from a support radius. Assign each distinct time $-x<\tau<J-x$ to the unique slot $j(\tau)$ with $t_{j-1}\le\tau<t_j$. Minimize $\sum_\tau f_{j(\tau)}(\tau)$ to obtain $g(x)$. Its integral for $0\le x\le1$ is $D_k$. Equivalently use any nondecreasing assignment of slots in $[P,R]$. Indeed one can separate consecutive assigned times by a cut whenever needed, putting tied cuts together. We disregard the finitely many endpoint exceptions per period.

Use the following periodic set $\mathcal W$ of wall times. Take $w=nk/E'$ for integral $n$ unless
$$
                          nk+2(i+1)=0\bmod M
$$
for some slot $i$ relevant within time $1/4$ of $w$, including immediate neighbors. For this choice use the **actual** gaps with $S'_i$ of GridPressure and $l'=(c'-qz')/e'$ with $hc'-qp_0=1$. Relevance means the gap meets the indicated time neighborhood. One may include a bounded number of further neighbors. As in [WallSampling §3](WallSampling.md), this rule is invariant under $w\mapsto w+1$ with slot change $-h$, and two successive candidates cannot both be excluded. Indeed after translating to a bounded interval the relevant labels range over a fixed bounded set and $k/M\to1/\sqrt3$. The largest distance between consecutive walls is at most
$$
                             w_0=2k/E'=O(1/k).
$$
Every needed start $I=O_i+E'w$ is physical, and $TI=I\bmod N$ because $k\mid I$.

Each interval between consecutive walls contains **at most one distinct mark**, by the separation in GridPressure §1. Moreover every mark is at least $c_0 k/E'$ from every wall for a fixed $c_0>0$. In fact the index $O_i+E'\tau$ of a mark differs by $O(1)$ from $TC+jT$ modulo $N$ for a chain center $C$ and bounded row offset $j$. This follows by the finite angle and time formulas, also on the reflected half. Now $T=-1\bmod k$, $k\mid O_i$ and the physical centers are uniformly off the horizontal walls by [PhysicalPrices](PhysicalPrices.md).

Restrict **every internal cut** $t_P,\ldots,t_{R-1}$ to $\mathcal W$ and call the minimum $g_\#(x)$ and its integral $D_\#$. Since $J>1$ there is always room for all cuts, which may coincide. This restriction concerns the cuts, leaving the time marks, signs, gap incidences and law comparisons unchanged.

**Theorem 1.** For every packing in the indicated setting,
$$
                         d\le d_Y\le D_\#+O(b_k).                  \tag{1}
$$
The table requires only boundedly many event types at fixed support. More precisely, the following rule is exact. In the ordinary assignment problem impose just the two extra requirements

* assign a time in the same open wall interval as $-x$ to slot $P$,
* assign a time in the same open wall interval as $J-x$ to slot $R$.

These requirements give $g_\#$. In particular only the preceding and following walls of each mark are needed in the height subdivision. If $\tau_L,\tau_R$ denote the respective times, omitting terms for missing times, then for **every** ordinary minimizing assignment,
$$
 0\le g_\#(x)-g(x)
 \le f_P(\tau_L)-f_{j(\tau_L)}(\tau_L)
                 + f_R(\tau_R)-f_{j(\tau_R)}(\tau_R).             \tag{2}
$$

To verify the rule, the two requirements are necessary. Conversely one can separate any two consecutive times assigned to different slots by a wall between them. A wall before the first time is available if it is assigned beyond $P$, and a wall after the last time is available if it is assigned before $R$. Use repeated cuts to skip slots. With no times choose one common wall. This proves sufficiency. Changing just the two assignments in an ordinary minimizer preserves their order and proves (2).

## 2. Sampling proof of (1)

First replace $S,l,a$ by $S',l',l'-J$, keeping $J$, the time marks, their slots, the walls and weights. All changes in the endpoints are $O(1/N)$ and the order of the actual sites holds by GridPressure §1. The margins there suffice for the unchanged mark incidences. The end indices $P,R$ change on a set of heights of length $O(1/N)$ per period. Hence the new restricted integral $D'_\#$ differs from $D_\#$ by $O(1/N)$, using the bounded absolute sum of the weights. In this section use the replaced endpoints.

Choose minimizing wall cuts measurably, extended by $-x$ before $P$ and by $J-x$ at and after $R$, respecting $t_{i+h}(x+1)=t_i(x)-1$. There are only finitely many choices in each period after subdivision by the endpoints and walls. Put
$$
               U_i(\tau)=\int_{-\tau}^{J-\tau}
                              \mathbf1_{\tau<t_i(x)}\,dx .
$$
As in [OrderedPressure (5)](OrderedPressure.md), these functions are nondecreasing in $i$, satisfy the lift rule and lie in $[0,J]$. They are zero up to the left endpoint of low and $J$ from its right endpoint. For $b_i=S'_{i-q+1}-(l'-J)$, in the low interval $(-S'_i,J-b_i)$ one has
$$
          U_i(\tau)-\tau=b_i+
                         \int_{b_i}^{S'_i}\mathbf1_{\tau<t_i(x)}\,dx.
                                                                    \tag{3}
$$
Indeed the internal range of cut $i$ is $b_i<x<S'_i$. Outside it use the specified extensions, and within it values $x<-\tau$ have indicator one and $x>J-\tau$ have indicator zero, up to null sets. Thus $U_i$ is right continuous, with slope **one** on low except at downward jumps on $\mathcal W$. There are no endpoint jumps, by the bounds and extensions. The absolute variation per slot is bounded solely in terms of the seed. Fubini's theorem gives
$$
                \sum_{\rm rows} f_i(\tau)(U_i-U_{i-1})(\tau)
                                =D'_\# ,
$$
summing over one period with weights counted once. This identity uses the strict upper inequality in the assignment rule.

In the phase coordinate $y=(i+1/2)z'+e'\tau$, take
$$
   G'=1/(J(e')^2),\quad C(y)=G'e'(U_i-U_{i-1})(\tau),
       \quad dw=G'e'\,dU_i,\qquad
       d\mathfrak n=G'\mathbf1_{\rm low}\,dy-dw .
$$
Then $C\ge0$, $\int C=1$, $C$ vanishes at resets and $dC=dw-dw(\cdot-z')$ with translation as in [PairedTests (8)](PairedTests.md). The same telescoping applies with jumps since the derivatives are supported on low and translation there preserves time. By (3), $\mathfrak n$ is **entirely atomic at physical self-conjugate low starts**, with total mass bounded independently of the support radius.

Use the correction $\chi$ of PairedTests (6) for $Y'$ there, which has separation at least $\delta(Y)$. Use its notation $\xi,R_1,\beta,L_t,L_r$ and write $\tau_{\rm tr}$ for the trimming level. With $\chi$ constant on the grid cells centered at $I/N$ put $V(y)=\chi(y+z')-\chi(y)$. At each atom the paired estimate in (6) there gives
$$
             2V(I/N)\ge-C_6\xi R_1-C_\xi\tau_{\rm tr}.
$$
In particular $\int V\,d\mathfrak n\ge-O(\xi R_1)-O_\xi(\tau_{\rm tr})$. The two constants are independent of the order statistic parameter $A_0$ of PairedTests. No density comparison is needed.

The atoms of $d\chi$ are half a grid step from all possible jumps of $C$. At each sampled step in a group the value of $C$ differs from $Ge(U_i-U_{i-1})(\tau)$ at the mark by $O_{A_0}(1/N)$, by the wall distance above, bounded slopes and GridPressure §1. Here and below constants subscripted by $A_0$ allow the resulting fixed support radius. The group sum of diagonal requirements apart from the mean is $-\mathcal Q f_i(\tau)+O_{A_0}(1/N)$ by GridPressure §4. Thus as in PairedTests (13),
$$
 \begin{split}
   \beta-\mathcal Q Ge D'_\#-O_{A_0}(1/N)
       &\le \int C\,d\chi=\int V\,dw\\
       &\le L_t+O(\xi R_1)+O_\xi(\tau_{\rm tr})+O_{\xi,A_0}(b_k).
 \end{split}
$$
The lower bound uses the mean and bounded variation of $C$. The upper bound uses the preceding atomic estimate and the low mean of PairedTests (6), with $G'-G=O(1/N)$. Insert $\beta=\mathcal Q\Gamma(\delta(Y'))+L_t+L_r$. The lower bound on $L_r$ in that result absorbs the errors in $\xi R_1$ by taking $\xi$ sufficiently small. Next choose $A_0$ sufficiently large so that PairedTests (7) absorbs $O_\xi(\tau_{\rm tr})$ whenever $\tau_{\rm tr}$ is above its floor. At the floor the term is $O_\xi(b_k)$. This proves (1). $\square$

## 3. Signs and gap positions

Return to the original table. Define the following sums over one period of the lifted slot marks. Write $f^+=\max(f,0)$, $f^-=\max(-f,0)$ and put
$$
 \begin{split}
  B_+&=\sum_{i,\tau} f_i^+(\tau)
        \big(\mathbf1_{A_i<\tau<A_{i-1}+w_0}
                   +\mathbf1_{B_{i+1}-w_0<\tau<B_i}\big),\\
  B_-&=\sum_{i,\tau} f_i^-(\tau).
 \end{split}
$$
Then
$$
             0\le D_\#-D_k\le w_0(B_++2B_-)=O(1/k).              \tag{4}
$$
In fact on the left in (2) one has $A_P<-x\le A_{P-1}$ and $-x<\tau_L<-x+w_0$. On the right $B_{R+1}<J-x\le B_R$ and $J-x-w_0<\tau_R<J-x$. In each case a given mark can occur this way for heights of total length at most $w_0$ per period, using the common lift. Bound the positive and negative contributions in (2) separately. The signed weights have bounded absolute sum. This proves (4).

Thus for nonnegative weights there can be no excess beyond $O(b_k)$ if positive rows avoid the displayed two strips, **even for concentration on every slot**. The second strip is the high interval enlarged on the left. The first is the horizontal image of a high interval enlarged on the right. The bound (2) can apply when (4) overcounts, for instance when an end charge already equals the optimizing charge.

## 4. Which events can give the error?

Ignore wall subdivisions for the moment. In the ordinary height problem take as events on the full line
$$
                  S_i,\quad S_i-a,\quad -\tau,\quad J-\tau       \tag{5}
$$
using all lifts of the **nonzero** rows and both endpoint lists. Count coincident events only once. Let $\Delta_{\max}$ denote the supremum of $\Delta(U)$ of [UnitDensity §1](UnitDensity.md) over ordinary minimizing tests, with all the original time marks including zeros in the definition of $\Delta$.

**Proposition 2.** Let $I$ be an open interval between consecutive events of (5). If $g_\#(x)>g(x)$ at an ordinary height $x\in I$ off the wall exceptions, then
$$
                              |I|\le C\,\Delta_{\max}.            \tag{6}
$$
For some nonzero mark $\tau$ with a positive difference in (2), one of the following holds.

* The event $-\tau$ has a distinct event of (5) strictly to its right at distance at most $w_0+C\Delta_{\max}$.
* The event $J-\tau$ has a distinct event of (5) strictly to its left at distance at most $w_0+C\Delta_{\max}$.

Here a nonzero mark means one with a nonzero weight in some slot at that time.

**Proof.** Use an ordinary minimizing assignment at $x$. A strictly positive difference on the left forces its first time to be assigned beyond $P$. This is the first of all the times in the window, since the open wall interval contains only one. Hence the first internal cut can be taken at $-x$. A positive difference on the right similarly allows the last internal cut at $J-x$. The implicated time has a nonzero weight somewhere. Remove zero marks, retaining the order of assignments at all nonzero marks. This assignment remains minimizing throughout $I$, since the nonzero list in the time window, the slots and the costs are unchanged.

Subdivide $I$ also at the events for the discarded marks. One open piece has length at least $|I|/C$, with a constant depending just on the fixed lists. On that piece choose the indicated outer cut rank, assigning any intervening zeros consistently. For example on the left one can take $t_P=-x$ throughout, with the next cuts of the same rank there too. The mark cell containing $-x$ has length at least that of the piece. On the right use $t_{R-1}=J-x$ and its cell. Complete to minimizing cuts on all pieces by the nonzero-slope interpolation of [OrderedPressure §2](OrderedPressure.md), extended by periodicity. The chosen cut is internal in index and its image of height measure contributes the entire length of the piece to the indicated cell deficit by [UnitDensity §4](UnitDensity.md). This proves (6). On the left $0<x-(-\tau)<w_0$ and the right endpoint of $I$ gives the required distinct event. On the right $0<J-\tau-x<w_0$ and use the left endpoint. $\square$

Take $W=\sqrt{k/\log k}$. At any point with
$$
                               d>D_k+W/N                          \tag{7}
$$
we have $\Delta_{\max}\le C(\log k)^2/W$ by UnitDensity (1), and $D_\#>D_k$ by (1) here. Thus the marks that can actually increase the answer are confined by Proposition 2. They must be close in height to an endpoint event, to another mark event of the same kind, or to one of the **opposite** kind shifted by $J$ in time. Only those marks need be counted for the upper bound in (4) at (7), since one can retain just positive differences in (2).

In the groups of [PellComparison §3](PellComparison.md) these are exact integer relations with at most $O(1+(\log k)^2)$ choices per indicated pair. Indeed compare two events in bounded lifts and multiply their difference by $e$. The angular change from the reference is, modulo one, $\zeta(\pm p_i\pm p_j)$ or $\pm\zeta p_i$ up to $O(W/N)$, where $p_i$ are the independent center shifts and $\zeta=T/N$. The terms $J$ and $a$ add fixed constants. For a pair of marks whose angular variables cancel identically the difference is fixed, hence cannot be both nonzero and tending to zero among the finitely many lifts. In every other case apply the separation $\gg1/W$ for distinct $\zeta m$ modulo one with $|m|=O(W)$ as in [UnitDensity (6)](UnitDensity.md). This gives the asserted count including reflections. A pair of distinct variables may still permit a common translation.

The estimates concern the pressure. They leave open how much of a loss interval the actual optimal score can cover continuously.

### Finite check

Run
~~~sh
python3 -B scripts/peak_paths/wall_cuts.py
~~~
The script compares direct wall cuts with 123,547 assignments on 180 signed tables and checks (2) on all 50,102 minimizing assignments. The restriction increases the minimum on 460 height intervals. Integer integration checks (3) and the value formula, including 2,406 downward jumps. The transfer to actual packings uses the estimates in §2.

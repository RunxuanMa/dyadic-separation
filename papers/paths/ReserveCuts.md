# Pairing end cuts with a reserve from another height

We use the exact [paired cuts](PairedCuts.md) to compare with the much smaller [ordinary table](OrderedPressure.md). A wide interval for **one internal cut**, even on a set of heights of length only $C/k$, can pay for the pairing of the other slots. We can use assignments above the minimum as well. The resulting estimate contains no logarithmic factors. It detects how much one would have to lose to open any one of the concentrated cuts.

## 1. The cost of opening a cut

Use the fixed tables, radius, both traces and extraction bounds of [StepRecovery](StepRecovery.md). Write $D=D_k(u)$ for the ordinary signed integral at the actual angles of a law $u$, $\mathscr P=\mathscr P_\infty(C,u)$ for its unboxed paired pressure, and $N=2Mk$. The comparison of programs below works on **every** law at those centers. All lengths are in the time or height coordinates of [WallCuts §1](WallCuts.md).

At height $x$, set $P=p(x)+1$, $R_x=p(x+a)+q$. Take every distinct mark time $\tau$ in $(-x,J-x)$, with lifts as usual. We may omit zero times, meaning times whose weights are all zero in the relevant slots. One can simply keep a fixed list of all marks. For a nondecreasing assignment $\mathcal A$ of times to slots in $[P,R_x]$, write
$$
             Q_{\mathcal A}=\sum_\tau f_{j(\tau)}(\tau),
                 \qquad g(x)=\min_{\mathcal A}Q_{\mathcal A} .
$$
Use open event intervals $I$ of the subdivision by $S_i,S_i-a,-\tau,J-\tau$ with the chosen marks and their lifts. Split at integers as well. On $I$ all the lists and costs are constant. If deleting marks for this subdivision, discard only times zero on all slots throughout the original period and the relevant lifts. Write $g_I$ for the minimum. For an internal cut $i$, $P\le i<R_x$, its available length is
$$
        \ell_i(x)=\min(\{J-x\}\cup\{\tau:j(\tau)>i\})
                  -\max(\{-x\}\cup\{\tau:j(\tau)\le i\}) .
$$
The open interval with these endpoints gives all positions up to endpoint conventions, allowing the other cuts to be placed consistently.

For a fixed constant $A_0$ to be chosen, form the nonnegative nondecreasing function
$$
   E(w)=\min\left(\{B_0\}\cup
     \{Q_{\mathcal A}-g_I: |I|\ge A_0/k,\quad
                 \sup_{x\in I}\ell_i(x)\ge w
                        \text{ for some internal }i\}\right),
                    \qquad 0<w\le1 .                             \tag{1}
$$
Use a fixed $B_0\ge1$ larger than all possible absolute differences of assignment costs. All costs are bounded because the support is fixed.

**Theorem 1.** There are constants $A_0,A_1,C$ depending only on the fixed bounds such that
$$
             \mathscr P-D\le
                   \frac{C}{N}
                   \left(1+\int_{A_1/k}^{1}\frac{E(w)}{w^2}\,dw\right).
                                                                    \tag{2}
$$
In particular any one assignment and cut in (1) of width $w\le1$ gives
$$
        \mathscr P-D\le
               C\left(\frac{1}{Nw}+
                         \frac{Q_{\mathcal A}-g_I}{k}\right).    \tag{3}
$$
If the width exceeds one use one. Equations (2)–(3) hold also for $d_Y-D$ at the data selected by StepRecovery (1), increasing $C$ by a fixed factor, and hence for $d-D$ at the input pressure. The distinction between assigned cost and test optimality in (1) permits a reserve of cheaper substitutions at different widths.

## 2. A common reserve interval

We recall the exact time convention from PairedCuts §§1–3. A cut in slot $i$ is placed at a vertex $s=O_i+n\bmod N$ where
$$
                O_i=(i+1/2)Z,\qquad E'=Ne',\qquad
                          \text{time}=n/E'.
$$
Every permitted internal cut is low. It must be physical with low conjugate, outside the exemptions on both sides, and its total assigned height must agree with that at $Ts$. We use as many self-conjugate physical walls as needed, at spacing at most $2k/E'$ with the local exclusions of PairedCuts. The centered group of steps at a mark is within $O(1/E')$ of that time, in every relevant lift. Distinct time marks are separated by more than $(2k+C_0)/E'$ for any fixed $C_0$ on large grids by [GridPressure §1](GridPressure.md). This includes the differences across a unit time translation. The changes of $S,l,J$ in the exact lift are $O(1/N)$.

Discard heights of total length $O(1/N)$ where the end slots differ or either end of the time window comes within $C_1/E'$ of a mark, with $C_1$ fixed large enough to cover all group offsets and grid endpoint errors. On these heights always use wall cuts. They cost $O(1/N)$ in the total. On every other height call it a boundary height if
$$
     z(x):= E'\min_{\tau}\min\{|{-x}-\tau|,\ |J-x-\tau|\}
                                                        \le 4k ,    \tag{4}
$$
using all chosen mark times with translates, with infinity for the empty set. Each nonboundary height can realize **every** ordinary assignment by self-conjugate walls in the exact program, with every group fully on the indicated side of each cut. Indeed there is a wall between consecutive marks leaving the fixed buffers, and before and after the extreme marks within the two outer times. Simultaneous cuts are allowed. This rule works also with the omitted zero times, since their midpoint coefficients do not enter (6) of PairedCuts.

For any one triple $(I,\mathcal A,i)$ contributing to (1), let $w_0=\min(1,\sup_I\ell_i)$ and suppose $w_0\ge A_1/k$ for sufficiently large $A_1$. There is a single open time interval $J_0$ of length at least $c_0 w_0$ that can be used at this cut over a set of heights in $I$ of length at least $|I|/8$, all nonboundary and nondiscarded, in the following strong sense. One can put the cut at **any eligible** sample there, and keep every other cut of the assignment on the admissible walls. The paired partner for the chosen sample must be provided separately.

Indeed the cut interval has endpoints each constant or moving by $-x$ on $I$. When one is constant and one moves, its length is at least half the supremum on the half of $I$ next to the larger end. There the interval contains a fixed subinterval of length half the supremum. For constant endpoints this is immediate. If both move the width is $J>1$ and restricting to a quarter of $I$, which has length at most $1/4$, leaves a common interval of length greater than $3/4$. Take a middle portion, leaving at both ends room proportional to $w_0$. There is room for walls in both buffers if $A_1$ is large. Thus other cuts of the same rank can use walls on either side, and all other ranks use their own walls. The boundary and discarded heights have total length at most $C_2/k$ in a period. Choose $A_0$ sufficiently large. This proves the claim.

## 3. Paying for the exceptional heights

We give the pairing construction, keeping the order of **all** internal cuts. Fix a boundary height outside the discarded set and take a minimizing ordinary assignment. If there are no times in the open window use walls. Otherwise put every cut between distinct assigned times at a wall with the prescribed buffers. It remains to place the first string of cuts before the first mark and the last string after the last mark. There are at most a fixed $H$ internal cuts per height.

Fix a large constant $A_2$, and consider $z=z(x)\le4k$ with $z\ge A_2$. Put
$$
                            w=A_2/z .
$$
We will take $A_2\ge 4 A_1$. If $E(w)<B_0$, choose a triple giving this value in (1) with its common interval $J_0$ and slot $i$ from §2. We claim that the two end strings can be placed on samples all of whose partners belong to that reserve interval in that slot.

In each of the two end intervals there is length at least $z$ in grid steps, by (4). Use only a portion of length at most $z$ and divide it in order between the cuts, leaving the midpoint and group buffers. One can give each cut a block of consecutive integer samples of length at least $c_3 z$, with $c_3>0$ fixed in terms of $H$, by choosing $A_2$ large. In a required slot $j$, as $n$ varies over such a block,
$$
              T(O_j+n) \bmod N
$$
runs by the conjugate step. It visits the target $O_i+E' J_0\bmod N$ as often as any prescribed fixed number, uniformly in the starting index, for sufficiently large $A_2$. The target has normalized length at least $c_4 w$. Indeed each block of length $\lceil C_3/w\rceil$ gives a hit by a denominator net for the bounded-type limit of $T/N$. Use a denominator between $C_4/w$ and $C_3/w$, with fixed $C_4$ large relative to $1/c_4$. The points of the denominator segment lie within the inverse denominator of a translated uniform mesh for the irrational step. The step error $O(N^{-2})$ over $O(k)$ steps is $o(w)$. Split the available block into the required number of such segments, taking $A_2$ large once for all.

An interval of length at most $4k$ in consecutive starts has boundedly many vertical wall crossings since they are spaced by $M$. The forbidden sets of modified starts and their conjugates are finite of bounded size. Remove those exclusions and also the self-conjugate starts, multiples of $k$, of which there are boundedly many in this interval. Choose enough hits above to leave one. The source is low by (9) of PairedCuts, using the inside buffers, and the target is low by the reserve interval. The two starts are therefore eligible. They can be assigned the desired cut and its partner. This proves the claim. The argument also allows the two strings to use the same reserve slot.

For each nonwall cut just used, send a request for the conjugate sample, with equal height measure, to the chosen triple. All choices can be made measurably, for instance by a fixed order within each finite list. Work modulo the common lift, in one height period. The total measure requested is at most $H C_2/k$. Increase $A_0$ so that this is smaller than the available height measure in **each** reserve of §2. Thus the requests can be filled on disjoint portions of the reserves, even when different triples have overlapping height sets. Explicitly group the requests by triple and target index. Take sets of the prescribed lengths successively from the unused heights, using that height measure has no atoms. On each such height use the reserve assignment, put its specified cut at the requested target and all the other cuts on walls. This increases the cost from $g_I$ by $E(w)$ per unit of height requested. On nonboundary heights not used as reserves use minimizing wall realizations. The assigned amounts agree on every pair because every nonwall occurrence is accompanied by its reciprocal request. Wall occurrences give no pairing error.

For $z<A_2$ or $E(w)=B_0$ simply use the wall rule without prescribing any assignments and pay a bounded cost. To be explicit, all internal cuts can be placed at a single common wall in the middle of the exact time window by PairedCuts §3. The absolute cost per height in the paired objective is bounded in terms of the fixed weights even if the groups split. Fully realized assignments contribute their ordinary cost times $\mathcal Q'_k e'/(\mathcal Q e)=1+O(1/N)$, by (5)–(6) and (10) of PairedCuts.

The measure of heights for which $z(x)$ lies in $[s,s+ds]$ within (4) has density at most $C_5/E'$ in $s$ by the finite number of marks. We therefore obtain
$$
       \mathscr P-D
          \le \frac{C_6}{N}\left(1+
                        \int_{A_2}^{4k} E(A_2/s)\,ds\right).
$$
The change of variable $w=A_2/s$ gives (2). Integrating first up to any given available width $w$ with the bound $Q_{\mathcal A}-g_I$ and then using $B_0$ gives (3), also if $w<A_1/k$. This proves Theorem 1. $\square$

## 4. Consequences for near-minimizing assignments

The following alternative includes height intervals much shorter than the width constraint on the cut. Let $1\le R_0\le k$ and suppose
$$
                             d>D+C_7 R_0/N                         \tag{5}
$$
at the data of StepRecovery (1), with $C_7$ sufficiently large. Then on **every** event interval of length at least $A_0/k$, every assignment of cost at most $g_I+R_0/k$ satisfies
$$
               \sup_I\ell_i<1/R_0
                       \qquad\text{for every internal cut }i .
                                                                    \tag{6}
$$
This follows directly by (3), since $N/k^2$ stays bounded. In particular if $|I|\ge\max(A_0/k,1/R_0)$, no such assignment can skip the first or last slot. Indeed otherwise one of the outer cut intervals has length $J$ or has slope of absolute value one on $I$. Its supremum is at least $\min(1,|I|)$. Here the assignment skips a slot if it sends no time to it, and there are at least two slots for the seeds under consideration. A cut on these intervals must be between **two different** times less than $1/R_0$ apart. One can use just nonzero times as explained in §1.

For example fix $R_0=W=\sqrt{k/\log k}$ in (5). Every pair of marks so obtained has only a **bounded** number of choices for its signed integer shift difference within one group of [PellComparison §3](PellComparison.md). Indeed the variation in their time difference multiplied by $e$ is a signed pair of shifts times $T/N$ modulo one up to $O(1/N)$. Two distinct integers in the relevant $O(W)$ range give a spacing $\gg1/W$, by bounded type. This also works for a reflection. Distinct times of one chain cannot be arbitrarily close at fixed radius. Therefore recording all such pairs still gives at most $\exp(O(\sqrt{\log k}))$ groups, as in [UnitDensity §5](UnitDensity.md). The earlier estimate there requires widths $O((\log k)^2/W)$ at this threshold, with a smaller allowed error in the assignment cost. Here even a single interval of heights of order $1/k$ with a sufficiently wide alternative of cost within $W/k$ rules out (5).

The result restricts the excess of true pressure over the signed table. The shift differences need not determine the free translations. When (5) fails, the remaining pressure strip may still carry continuous loss.

### Checks

Run
~~~sh
python3 -B scripts/peak_paths/reserve_cuts.py
~~~
The integer regression on nine Pell grids assigns 1,632 cuts before the first time and 1,683 cuts after the last time. Each obtains its own height interval, including when they use the same reserve slot. All 89,046 cut occurrences are checked for order, physical incidence and exact equality with the conjugate totals. The script also makes 3,648 rational comparisons of the two cost bounds on small step functions. The marks and heights are test inputs. The proof of (2) uses no search over the square.

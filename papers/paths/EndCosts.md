# Transporting the cost of skipping an end slot

The small height interval in [WallCuts §4](WallCuts.md) can end at an event of the opposite kind, involving a shift by $J$. Such an event alone cannot explain an appreciable difference between the paired and ordinary pressures. We give a one-sided test which also imposes a strict inequality on the fees at a nearby mark. It applies even when the original assignment occurs only on an arbitrarily short event.

## 1. Sliding an assignment with signed fees

Use the ordinary assignment in [ReserveCuts §1](ReserveCuts.md), on a common lift. Thus the times in $(-x,J-x)$ are assigned in nondecreasing order to slots
$$
         P=p(x)+1,\qquad \ldots,\qquad R=p(x+a)+q,\qquad
         p(x)=\max\{i:S_i\le x\}.
$$
Write $f_i(\tau)$ for the fee assigned to slot $i$ at time $\tau$, including zero when absent, and $g(x)$ for the minimum. Take a common finite set of all times in the ranges in use, keeping even the zero times. Work off the event heights. The data can be arbitrary signed fees with the usual lift. Assume $P<R$ throughout, as holds for the large orders of [ExtraRows](ExtraRows.md). Define
$$
   b_L(x)=g_{[P+1,R]}(x)-g(x),\qquad
   b_R(x)=g_{[P,R-1]}(x)-g(x),                                   \tag{1}
$$
where the subscripts restrict the available slots. These numbers are nonnegative. The first vanishes exactly when some minimizing assignment skips the first slot, with the analogous statement at the last.

**Lemma 1.** For $0<y-x<J$, while $P$ is unchanged,
$$
 b_L(y)\le b_L(x)+
              \sum_{-y<\sigma<-x}(f_{P+1}(\sigma)-f_P(\sigma))_+. \tag{2}
$$
For $0<x-y<J$, while $R$ is unchanged,
$$
 b_R(y)\le b_R(x)+
     \sum_{J-x<\sigma<J-y}(f_{R-1}(\sigma)-f_R(\sigma))_+.         \tag{3}
$$
In particular an increase of the opposite slot index and loss of the last times in the window do not cost anything in (2).

**Proof.** For (2) take a minimizer $A$ skipping $P$ at $x$, of cost $g(x)+b_L(x)$, and any unrestricted minimizer $B$ at $y$. Replace the common portions by their coordinatewise minimum at $x$ and maximum at $y$. The total cost of the two assignments is unchanged, with no assumption on signs. At $x$ the minimum is a permissible assignment since the common part is initial, its upper slot bound is respected, and $P$ has not changed. It costs at least $g(x)$. At $y$ the common part is final, its upper slot bound is $R_y\ge R_x$, and it skips $P$. The new assignment at $y$ thus costs at most $g(y)+b_L(x)$. Raise any remaining assignments of $P$ there to $P+1$. These are only at new earlier times. This proves (2). Reverse slots and time, or exchange minimum and maximum for the common portion, for (3). $\square$

The same proof without the final raising transports a specified assignment of excess $\epsilon$ at $x$ to one of excess at most $\epsilon$ at $y$ which on every common time assigns at least as large a slot, for $y>x$. This version allows the first slot to change too, since the minimum at $x$ remains in its range. Similarly one can transport towards smaller heights with the reversed comparison.

## 2. From a single height to paired pressure

Use the fixed data of [StepRecovery](StepRecovery.md), the finite lists in [ReserveCuts](ReserveCuts.md), and their constants. Write $D=D_k(u)$ and $\mathscr P=\mathscr P_\infty(C,u)$. Let $H_L=S_P-x$ and $H_R=x-(S_{R-q}-a)$ at the original height $x$. These are the distances in the indicated directions to the next change of the corresponding end slot. Define
$$
 \begin{split}
 B_L(x,w)&=\sum_{-x-w<\sigma<-x}
                         (f_{P+1}(\sigma)-f_P(\sigma))_+,\\
 B_R(x,w)&=\sum_{J-x<\sigma<J-x+w}
                         (f_{R-1}(\sigma)-f_R(\sigma))_+ .
 \end{split}
$$

**Theorem 2.** For either end $i=L,R$ at **any** nonevent height and $0<w\le\min(H_i,1/2)$,
$$
          \mathscr P-D\le C\left(
             \frac1{Nw}+\frac{b_i(x)+B_i(x,w)}{k}\right).        \tag{4}
$$
The same estimate holds for $d-D$ on the actual data of StepRecovery, for both traces. One also has the integrated version
$$
       \mathscr P-D\le
         \frac{C}{N}\left(1+\int_{C'/k}^1
                                 \frac{\mathcal B(w)}{w^2}\,dw\right),          \tag{5}
$$
where $\mathcal B(w)$ is the infimum of $b_i(x)+B_i(x,w)$ over all admissible choices just stated, capped by a fixed bound on the possible assignment cost differences. Use the cap if there is no choice.

**Proof.** Take the left end and the interval of heights $(x,x+w)$. The number of events in an interval of this length is bounded by a fixed $M-1$, including period subdivisions. Choose an open subinterval of length at least $w/M$ with no event inside. At its midpoint $y$ the distance from the left outer time $-y$ to the first time in the window is at least $w/(2M)$, since the entrance of each mark is an event. With no times the available width is $J>1$. A minimum on $[P+1,R_y]$ leaves that width for the first internal cut, and by Lemma 1 its excess is at most $b_L(x)+B_L(x,w)$. The proof from the right on $(x-w,x)$ is identical with (3). Thus for $w\ge M A_0/k$ this supplies [ReserveCuts (1)](ReserveCuts.md) with
$$
                        E(w/(2M))\le \mathcal B(w)
$$
using its cap. Now use ReserveCuts (3) for (4). For smaller $w$, the general $O(1/k)$ error, also immediate from ReserveCuts (2) with its cap, suffices since $N\asymp k^2$. Choose $K\ge 2M$ so that $K A_1\ge M A_0$. For $KA_1/k\le w\le 1/2$ use $E(w/K)\le\mathcal B(w)$ by the same argument. In ReserveCuts (2) this covers the integration up to $1/(2K)$, above which one uses the cap. Changing variables gives (5) with $C'=K A_1$. The upper bound of StepRecovery adds $O(1/N)$, absorbed in both formulas. $\square$

## 3. A directed test using only one kind of event

Let $2\le R_0\le k$. Suppose
$$
                 d>D+C_0 R_0/N                                    \tag{6}
$$
at the data of StepRecovery, or use $\mathscr P$ for $d$. Here $C_0$ is sufficiently large in terms of the fixed lists. Then for either end at **every** nonevent height with $H_i\ge 1/R_0$,
$$
               b_i(x)+B_i(x,1/R_0)> R_0/k .                       \tag{7}
$$
This follows by substitution in (4). In particular once a minimum omits the first slot, only a change in that very slot or a new earlier time with a suitable fee can prevent the construction of a reserve.

Use the common walls of [WallCuts §1](WallCuts.md), spaced at most $w_0=2k/E'$. On these grids
$$
                     \mathscr P\le D_\#+O(1/N).                   \tag{8}
$$
Indeed discard heights of total length $O(1/N)$ where either end is within $C/E'$ of a time mark, or the end indices change on passing to the exact coordinates of PairedCuts. On the other heights realize an ordinary wall-restricted minimizer by those same walls. There is one qualification. An end can cross a wall under the $O(1/N)$ perturbation of the outer times and the exact midpoint buffers. Only the preceding and following wall of **each mark** matter for the assignment rule of WallCuts (2). Discard the $C/E'$ neighborhoods of the heights for those walls too, at an additional cost $O(1/N)$. All groups are a distance $\gg k$ in steps from the walls. Between successive groups use separating walls, with repetitions. If no time occurs, put all cuts at one common interior wall. Thus the end and group buffers are respected. These walls are eligible since they are physical self-conjugate starts, inside low for internal cuts and disjoint from the exemptions (the excluded core starts and their conjugates are off the horizontal walls). On discarded heights use the common middle wall of [PairedCuts §3](PairedCuts.md). The exact costs in its (6) and (10) differ in total from the restricted ones by $O(1/N)$, by the bounded costs and the factor $\mathcal Q'_k e'/(\mathcal Q e)=1+O(1/N)$. This proves (8).

**Corollary 3.** Under (6), one of the following left or right configurations occurs at some generic height $x$ and some ordinary minimizing assignment $j$. All times and slots are on the same lift. A positive constant $c$ depends only on the fixed lists.

* On the left, $-x<\tau<-x+w_0$, $j(\tau)>P$ and
$$
             f_P(\tau)-f_{j(\tau)}(\tau)>c R_0/k .
$$
Either $0<\tau+S_P<w_0+1/R_0$, or there is an earlier time $\sigma$ with
$$
       0<\tau-\sigma<w_0+1/R_0,\qquad
                    f_{P+1}(\sigma)-f_P(\sigma)>c R_0/k .         \tag{9}
$$
* On the right, $J-x-w_0<\tau<J-x$, $j(\tau)<R$ and
$$
             f_R(\tau)-f_{j(\tau)}(\tau)>c R_0/k .
$$
Either $0<l-S_{R-q}-\tau<w_0+1/R_0$, or there is a later time $\sigma$ with
$$
       0<\sigma-\tau<w_0+1/R_0,\qquad
                    f_{R-1}(\sigma)-f_R(\sigma)>c R_0/k .         \tag{10}
$$
The alternative after each first difference holds at **every** generic wall discrepancy of that sign, even for an arbitrarily small positive first difference, with $\tau$ the time in the corresponding end wall interval.

**Proof.** By (8), StepRecovery and (6), $D_\#-D$ exceeds a fixed multiple of $R_0/N$. The positive differences in WallCuts (2) occur over total height measure $O(1/k)$, by the fixed number of times and $w_0=O(1/k)$. Thus some difference has the required size. In the left case the first time is assigned beyond $P$, so $b_L=0$. If $H_L<1/R_0$ use the first alternative. Otherwise (7) supplies a $\sigma$ in $(-x-1/R_0,-x)$ with the required difference since the number of summands is bounded. On the right $b_R=0$ and $l-S_{R-q}-(J-x)=H_R$, giving the other result. $\square$

Thus closeness to an event of the **opposite** kind, shifted by $J$, is never enough on its own for (6). This conclusion applies even to individual assignments on intervals much shorter than $1/k$. It uses neither nonnegativity nor uniqueness. At $R_0=W=\sqrt{k/\log k}$ the displayed time comparisons, without a shift by $J$, have only boundedly many possible integer right sides within a group of [PellComparison §3](PellComparison.md). Indeed multiplying by $e$ gives a pin or a signed pair comparison to precision $O(1/W)$ as in [WallCuts §4](WallCuts.md). The rotations $\zeta j$ for $|j|\le C W$ are separated by $\gg 1/W$ for distinct integers $j$. An identically canceled angular variable in a comparison of two times would give a fixed difference, which cannot be strictly positive and tend to zero. These restrictions alone do not exclude a joint translation or estimate the length of the set of continuously attained scores.

### Replay

Run
~~~sh
python3 -B scripts/peak_paths/end_costs.py
~~~
The script checks both end inequalities and minimizes over possible continuations independently for 809,016 transports. Of 108,719 table pairs, 60,465 have tied minima on at least one side. The tests include all ternary signed fee tables with two fixed slots and at most four times, and longer lists with changes to both slot bounds. The positive bound is attained in 42,123 end tests. The grid comparison uses the proofs above.

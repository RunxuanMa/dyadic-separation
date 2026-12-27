# Transport on nine gaps

We prove the continuous test estimate used in [NineGrid](NineGrid.md). All lengths denoted by lower-case $s_i,t,a,J,l$ here are in units of the total high length $e$. In particular $J$ in this note is a length. The argument uses [NineLoads](NineLoads.md) on each of two different sizes of an interval of integers. A short interval is useful only on a restricted part of a circle. Its largest possible measure determines both the peak separation and the first cost of moving away from it.

## 1. Tests by an integer choice

Put
$$
 z=(35+\sqrt3)/47,\quad e=9z-7=1/(14+9\sqrt3),\quad
 l=(4-5z)/e=1+\sqrt3,\quad \theta=47/(4\sqrt3),
$$
$$
 A_*=1/e,\quad G=2\theta A_*,\quad J=1/(2\theta e),\quad
 a=l-J,\quad D=1-a .
$$
In particular $.55125<a<.55126$, $a/D<1.23$, $J-a>1$ and $4/9<D$. Use the same formulas for $z$ sufficiently close to this one (with $l=(4-5z)/e$ and $\theta$ fixed).

On the circle of circumference one take
$$
 X_i=iz-eS_i,\qquad S_{i+9}=S_i+1,\qquad s_i=S_{i+1}-S_i\ge0.
$$
The forward gap after $X_i$ ends at $X_{i-5}$, with length $e(l+S_i-S_{i-5})$. These lengths sum to one by $9(4-5z)+5e=1$, and the gap order is a single cycle. Call $[X_i-es_i,X_i]$ high and the remaining open intervals low. Use coordinate $\tau$ in gap $i$ with point
$$
                y=X_i+e(\tau+S_i)=iz+e\tau.
$$
Low extends from $-S_i$ to $l-S_{i-4}$ in this coordinate.

Take nondecreasing piecewise linear $U_i$ with slopes in $[0,1]$, satisfying
$$
 \begin{split}
 &U_{i+9}(\tau)=U_i(\tau+1),\qquad U_i\ge U_{i-1},\\
 &U_i(\tau)=0\quad(\tau\le-S_i),\qquad
 U_i(\tau)=J\quad(\tau\ge l-S_{i-4}).
 \end{split}                                                       \tag{1}
$$
The test in gap $i$ is
$$
       w(y)=G U_i'(\tau),\qquad C(y)=Ge\big(U_i(\tau)-U_{i-1}(\tau)\big).
                                                                    \tag{2}
$$
Then $w$ is supported on low up to endpoints, $0\le w\le G$, $C$ is nonnegative, continuous, $G$-Lipschitz, zero at every site and
$$
                     C'=w-w(\cdot-z),\qquad \int C=1 .
$$
Indeed shifting back by $z$ takes the point to the same $\tau$ on the preceding index, or to its preceding high interval where $w=0$. In the integral extend each difference across the line by zero. Telescoping over nine indices gives $Ge^2J=1$.

Here is a family allowing pointwise optimization. Use the integer function $p(x)$ with $S_{p(x)}\le x<S_{p(x)+1}$, right continuous across ties. Choose a step function $I(x)$ with finitely many pieces per unit and
$$
   I(x+1)=I(x)+9,\qquad p(x)+1\le I(x)\le p(x+a)+5 .
$$
Set
$$
              U_i(\tau)=\int_{-\tau}^{J-\tau}\mathbf1_{I(x)\le i}\,dx .
                                                                    \tag{3}
$$
This satisfies (1). In fact $I(x+J)\ge I(x)$ since $J-a>1$, giving the slope bounds. For the endpoint conditions, $I(x)\le i$ requires $x<S_i$ and holds if $x<S_{i-4}-a$. Thus $C(y)/(Ge)$ is the integral over $[-\tau,J-\tau]$ of the indicator $I(x)=i$. For each $x$ modulo one we will restrict the choices to the first
$$
                   L(x)=\min(9,5+p(x+a)-p(x))                      \tag{4}
$$
allowed slots. For a fixed point in a gap, at most one of these choices can contribute to that integral, including all lifts of $x$, since the choices are consecutive and the shift is nine.

Two modifications will be useful.

* For any $0<\beta<J$ one may replace
$$
               U_i(\tau)\ \longmapsto\
               \max\big(U_i(\tau),\,\min(\beta,(\tau+S_i)_+)\big).   \tag{5}
$$
This preserves (1) and **cannot increase** $C$ at a point with $\tau+S_{i-1}\ge\beta$, since the two values are then raised to the same floor if necessary. When $S_0=0$ it gives $C(z)\ge Ge\min(\beta,S_1)$.
* One may require $w=0$ in an additional buffer of width $\epsilon e$ on low at both ends at cost $O(\epsilon)$ in the uniform norm of $C$. In the local offset $b=\tau+S_i$ write $W_i(b)=U_i(b-S_i)$. Then $W_i(b)\ge W_{i-1}(b-s_{i-1})$. Mix with the common ramp $\min(J',b_+)$, $J<J'<l$, to height $J/(1-r)$ with $r=O(\epsilon)$ sufficiently large compared to $\epsilon$. Multiply by $1-r$ and use argument $(b-rl/3)/(1-r)$. This preserves the comparison, since the shift in the argument is at least $s_{i-1}$. Both low endpoints have the required buffer. The same procedure transports any fixed limiting test to lengths converging to the indicated ones, with uniform error $o(1)$. Take $r\to0$ slowly enough that each new $s_i$ is at least $(1-r)s_i$, with length and height errors negligible compared to $r$. Use the new $J$ in the target height and keep $J'$ fixed. The number of pieces remains bounded for a fixed test.

## 2. Path costs

Assume $S_0=0,\ S_{-i}=-S_i$. Consider a partition of four into chains. Each chain has a finite list $y_j=y+jz$ and the levels of NineLoads for that many columns. Write $f_j$ for the corresponding quadratic there. The list is partitioned into consecutive blocks of size at most four. Within a block each argument followed by another in the block is high. The level comparisons of NineLoads hold at block breaks. We want to bound the sum over the chains of
$$
                      \sum_j(C(y_j)+C(-y_j))f_j .                  \tag{6}
$$
Chains of length one may be discarded. All lists may differ.

For each $x$ in (4), **one block can charge at most one slot, once**, considering just one sign of the arguments. Here and below we ignore null sets of $x$. For two entries write $y_j=X_v-eu$, $0\le u\le s_v$. In gap $v+5$ the coordinate is $\tau=l-S_v-u$. For this argument to contribute, its lift of $x$ must be in
$$
                   [S_v-a,S_v-a+u] .
$$
The second argument in gap $v+1$ has $\tau=-S_v-u$, and its lift must belong to $[S_v+u,S_{v+1}]$. For the same residue modulo one the second lift could only be one more than the first. But then the slots $v+5$ and $v+1-9$ differ by more than eight. For $m=2,3$ successive high links all intermediate points must be sites. Indeed the first image lies just after $X_{v+1}$ at distance at most $e$, below the shortest low length. Thus $u=s_v$, and any further intermediate high step has zero length. The last lift must belong to $[S_{v+m-1},S_{v+m}]$, with slot $v+m$. Again the shift would be one and the slots are too far apart. Reflection reverses the block since the negative of the image of a high point is high. This proves the assertion for both copies.

For each $x$ pick a slot minimizing the sum of the nonnegative contributions $(f_j)_+$, using both signs and all lists. This gives a step choice, with complexity bounded for a bounded list. By NineLoads the minimum is at most $M_{L(x)}$ since we can assign both weights of a block to its charged slot for each copy. Put
$$
                   E=\{x\bmod1:p(x+a)-p(x)\le3\}.
$$
Then $|E|\le D$. Indeed the complementary arc of length $D$ must contain at least six of the nine steps, counting multiplicity. Two such arcs cannot be disjoint. Thus $E$ and $E+[D,a]$ are disjoint up to endpoints. Adding an interval of length $a-D$ to a nonempty finite union of intervals increases its length by at least $a-D$ unless it fills the circle, as seen by shortening the complementary gaps. This gives the assertion. Hence (6), summed over the chains, is at most
$$
        Ge\,[\,|E|M_5+(1-|E|)M_9\,]\le GeD                           \tag{7}
$$
by monotonicity, $a/D<1.23$ and (1) of NineLoads. There is a uniform strict gap for a partition into shorter chains. The deficit for a chain of four controls $1-v_*$ from that lemma and $D-|E|$. For the latter use $M_9\le4/9<D$ in interpolating between $|E|=0,D$.

For one chain of four the site data in the application have the form
$$
      S_1=\cdots=S_4=t,\qquad S_5=\cdots=S_8=1-t,\qquad 0\le t\le1/2 .
                                                                    \tag{8}
$$
In this case $E$ has at most two pieces modulo one,
$$
            (t,1-t-a),\qquad (1-t,1+t-a).
$$
Only one can have positive length, with five slots $5,\ldots,9$ in the first case or six slots $9,\ldots,14$ in the second. In particular
$$
        |E|=\max(0,D-2d),\qquad d=\min(t,1/2-t).                    \tag{9}
$$
Any sequence approaching equality in (7) has $d\to0$.

## 3. Stability and bounded complexity

For the chain of four, write $p_*=1-v_*$, using selected maximizing entries as in NineLoads. Suppose the deficit is small, so $p_*,d$ are small. Three consecutive blocks, denoted $A,C_0,B$ in that order, correspond to the three descents of the dominant full trajectory. Their selected $(v,w)$ pairs are within $O(p_*)$ of $(0,0),(1,0),(1,1)$. If a block is fictitious, count its maximum as zero. With errors $-\eta$ at the breaks, use the $O(\eta)$ adjustment in NineLoads. Statements about the levels then have an additional $O(\eta)$ error. Let $m$ be the list length.

The sum of all positive block maxima outside these three is $O(p_*^2+m\eta)$. Indeed only trajectories of total probability $p_*$ contribute there, with total of their roots at most $3p_*$. Thus it suffices to minimize using just the **positive parts on the three blocks**. The test has bounded complexity independent of $m$. In the estimates below any $O(m\eta)$ may be paid separately. Write $B_E$ for the integrated minimum over $E$ for just these three blocks, in units of $Ge$. Outside $E$ the minimum for them is zero since nine slots exceed six. We have
$$
                    B_E\le |E|-c p_*+O(m\eta)                     \tag{10}
$$
for a constant $c>0$. Indeed the minima are bounded by $M_5+O(m\eta)$ on $E$ and Lemma 1 of NineLoads applies. The same statements with errors remain valid if one first replaces the saturated middle levels as in that lemma.

Here are further consequences when $|E|-B_E$ is small. Each of the three maxima is at least $.45$, since the minimum over at least five slots is at most two fifths of the sum of the three positive maxima, and each is at most $1+O(\eta)$. In particular all three blocks are real. Denote their maximizing levels by subscripts. Then $u_A>.6,\ x_B<.4$ by the formula for $f$ with the indicated middle levels. For example $f_A\le u_A^2+O(p_*+\eta)$ and $f_B\le(1-x_B)^2+O(p_*+\eta)$. Moreover
$$
  1-u_{C_0}+x_{C_0}\le C\big(|E|-B_E+p_*+m\eta\big).              \tag{11}
$$
Indeed $f_{C_0}=1-u_{C_0}(1-u_{C_0})-x_{C_0}(1-x_{C_0})+O(p_*+\eta)$. A loss proportional to $1-u_{C_0}$ holds both there and at $A$, by monotonicity. A loss proportional to $x_{C_0}$ holds there and at $B$. At each $x\in E$, of the four copies from either such pair at least one must be a singleton in a slot if all slots are hit, since there are at most six hits. If a slot is missed the bound is automatic. Integration proves (11).

Prescribe a median by $v_0\le1/2\le v_1$ at entries with indices zero and one. The first two of the three blocks must then be within boundedly many entries of zero. By monotonicity, the break conditions before $A$ and after $B$, and (11), all levels sufficiently far before the three blocks are $O(|E|-B_E+p_*+m\eta)$, and one minus the levels sufficiently far after obeys the same bound. For instance $u$ before $A$ is at most $v_A+\eta$, $x$ after $B$ is at least $w_B-\eta$. The other outside tails follow from the middle pairs and (11). Thus for a list extending past these blocks on both sides, the minimum test on the three blocks gives
$$
  \frac1{Ge}\sum_j(C(y_j)+C(-y_j)) f_j
     \ \le\ D-2d-c'(p_*+\mathcal T)+O(m\eta)                      \tag{12}
$$
where $\mathcal T$ is the sum of the left levels and the right deficits at entries $-20,20$, and $c'>0$. This follows by absorbing the $O(p_*^2)$ cost of all remaining blocks. The bound concerns full cumulative levels, including mass beyond a truncation.

## 4. The labels at equality

We give the details because a high step could join two consecutive entries, and because the two endpoints of (8) have different numbers of slots. Pass to a limit with $d,p_*,m\eta\to0$ and $B_E\to D$. Each change of gap at a site is harmless, since the contribution at a site is zero. On almost every $x$ in the limiting $E$, the three blocks must hit every slot with total at least one there. This follows by passage to the limit of the integrated minima, whose summands are indicators of intervals times bounded factors. The minimum is at most one since at most six hits cover five or six slots and each individual factor is at most one in the limit.

At $t=0$ use labels $5,\ldots,9$ with $x\in(0,D)$. A point in one of these gaps with coordinate $\tau$ hits its label on
$$
                     (0,D)\cap[-\tau,J-\tau].
$$
Its reflection uses label $14-i$ with coordinate $l-1-\tau$ (when at an endpoint take one-sided limits). At $t=1/2$ use labels $9,\ldots,14$ and $x-1/2\in(0,D)$. The same formula holds with $h=\tau+1/2$ instead of $\tau$, and reflection uses $23-i$ and $l-1-h$. For the first case write $h=\tau$ as well. The full interval is hit just when $0\le h\le l-1$. Gap indices in these assertions always use the listed lifts.

In the first case the only nonzero high link goes from label 9 to 5 through the interval ending at $X_4$. For $y=X_4-eu$ with $0\le u\le1$, the first and second entries have $h=l-u,-u$. Before and after such a block the other two blocks would have to supply labels $6,8$ and the self-reflected label $7$. In detail, low steps advance a gap label by one. A zero-length high link has both entries at sites and cannot be a contributing block. No second positive high link is reachable in the three blocks, since returning from 5 to 9 takes four low steps. The other two blocks must therefore be singletons, both before or both after the pair to reach 7. The pair alone must supply 5 and 9, with its two copies, almost everywhere. For $0<u<1$, the first entry hits only for $x\le u-a$ and the second only for $x\ge u$. Their union misses positive length. Thus $u=0,1$ are the only possibilities. At either endpoint one entry is a site, so only the other can contribute. A block with extra zero links has no additional nonzero contributions, and the same argument applies by ignoring site entries. More explicitly for a block starting at the left endpoint of a positive link, the next point is a site and all further images in that block are sites since the following high length is zero. For a positive link at the right endpoint the preceding length is zero.

In the second case the positive links are $14\to10$ and $13\to9$. In the former case ($v=9$) the two values of $h$ are $l-1/2-u,-1/2-u$, $0\le u\le1/2$. The second never contributes since $D<1/2$ and the first covers all only at $u=1/2$. In the latter case ($v=8$) the values are $l-u,-u$, forcing $u=0$. This uses the fact that all six copies must hit almost everywhere. For contributing blocks these two links cannot be in the same three blocks. Away from a junction through a site, at least three low steps intervene from the end of one to the start of the other. At the forced endpoints the inactive argument is a site, and the neighboring arguments on that side are sites until leaving the block or reaching another positive link. In particular an inactive site cannot separate two active arguments of the three blocks. The adjacent pair of high intervals in successor order at 8 and 9 causes no exception. A block crossing both would use the **left** endpoint at 8 and the **right** endpoint at 9, giving no hit.

Consequently the three contributing arguments have consecutive labels in the short list, with common $h$. To see this also at boundaries, a singleton at a site cannot be a contributing block. If an active high step has an inactive member at one end, the argument beyond that end is a site as just described, so it must be at the outer end of the three blocks. A step at a high endpoint between blocks either starts or ends at a site. All other steps between contributing arguments are low. Consecutive labels covering the slots together with their reflections must be
$$
 \begin{array}{c|c|c}
     t&\text{three direct labels}&\text{multiplicity}\\\hline
     0 &5,6,7\ \text{or}\ 7,8,9&7\text{ twice, others once}\\
     1/2&9,10,11\ \text{or}\ 12,13,14&\text{all once}.
 \end{array}                                                       \tag{13}
$$
In particular $0\le h\le l-1$ by the singleton hits. These descriptions imply that on the closed middle third of the limiting short interval the first label (5 or 9) has a single hit also on all sufficiently close lists. Site entries disappear there. Indeed the selected slot conditions use the interval endpoints in the displayed hit formulas, and the active hits cover the entire open interval with slack on the middle third. Extra entries limiting to sites have no hits on this compact subinterval, as follows also by intersecting their lift intervals with the slot conditions in (3).

### 4.1 Two refinements of (12)

First, one may keep (12), with a smaller constant, and obtain an interval of fixed positive length inside low where both $C$ and $G-w$ have fixed positive lower bounds, and whose translate by $z$ avoids the sites. For this purpose mix the minimizing test equally with the test in which we override the choice on the middle third just described by always taking 5 or 9 respectively. The extra test costs at most $Ge(|E|+O(p_*^2+m\eta))$ by the single hit there and the minimizing rule elsewhere. Here and in this refinement the hypotheses mean convergence to equality. Constants may be chosen on the limiting subsequence. In the gap of this first label, $S_i\to1$ in both cases. At offset $.95e$ in the first case or $.5e$ in the second, the interval in (3) contains the middle third. Thus $C$ is bounded below there. The remaining low length is strictly greater than $Je$ (the full low length tends to $e(l+1)$ or $e(l+1/2)$). Since the integral of $w$ on this gap is $GJe$, either $C$ stays above half that bound and there is surplus length, or $C$ decreases by a fixed amount while positive and $-C'\le G-w$. The bounded number of pieces yields the required subinterval. Shrinking it avoids the finitely many endpoints and translated sites. This works after the small buffer in §1.

Second, discard a finite set of initial phases, so that none of the bounded central arguments in the limit is a site, a high endpoint or one of the endpoints $h=0,l-1$ of (13). These exclusions and their bounded translates and negatives are finite. For all remaining limiting phases the three blocks are singletons and $0<h<l-1$. The three direct arguments in (13) and their three reflections satisfy $\tau+S_{i-1}>0$. In the first case $S_{i-1}\ge0$ and in the second $S_{i-1}\ge1/2$. Use (5) with sufficiently small fixed $\beta>0$ on the minimizing test. It cannot increase any of these six coefficients and changes the cost of the remaining **positive** terms by at most $O(p_*^2+m\eta)$. Thus (12) holds for a test with
$$
                    C(z)\ge Ge\min(\beta,t).                      \tag{14}
$$
No strict lower bound on $t$ was assumed.

For such a generic limit the selected levels have the following simple description. The three singletons are at indices $0,1,2$ by the median convention. Their $(v,w)$ levels are $(0,0),(1,0),(1,1)$. At $t=1/2$ the four columns are the three binary strings of the full trajectory, read by rows. At $t=0$ the same is true except that either $u$ on the first may decrease to any value at least $1/\sqrt2$, or $x$ on the last may increase to a value at most $1-1/\sqrt2$. Indeed two successive single-hit factors must equal one, and the repeated-label factor must be at least $1/2$. Substitute the middle levels into $f$ and use (11), monotonicity and the break conditions. All earlier levels are zero and all later ones are one. These are necessary conditions, with no assertion that all splits can be realized.

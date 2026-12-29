# Pressure from a translated staircase on arbitrarily many columns

The positive-prefix comparison of [PairSteps](PairSteps.md) gives a rigidity result for chains of any length that follow one staircase. We also give a reduction to this form on **every three-column chain**. The reduction of a law can increase some fees, so we keep track of what it implies for the original law.

## 1. Two changes that never lower a fee

Use saturated laws on the slices of [PairSteps §1](PairSteps.md). Fix a chain in one half, with $m\ge2$ columns. Use blocks of rows ending at each low link as in that note. The blocks have length one or two. Denote the row vector by $u(j)$, appending endpoints $u_0=0,u_{m+1}=1$ for its fee
$$
              f(u)=\tfrac12\left(\sum_{i=0}^m(u_{i+1}-u_i)^2-1\right).
$$
As usual change the reflected chain by reversal and complementation. In each block $t$ choose **any** row of maximum fee and put its vector $U(t)$ on the whole block. This operation preserves feasibility. Within a block only monotonicity is necessary. Across blocks every coordinate at the new row on the left is bounded above by the original last value on the left, and every new value on the right is at least the first original value on the right. It follows that
$$
       U_i(t)\le U_i(t+1),\qquad
       U_i(t)\le U_{i+1}(t+1)\quad(i<m).                          \tag{1}
$$
Conversely (1) suffices for block-constant laws.

When $m\ge3$ also put
$$
          U_1(t)=U_2(t+1),\qquad U_m(t)=U_{m-1}(t-1),             \tag{2}
$$
leaving the inner entries alone. The replacements are made on all blocks simultaneously. These are admissible by (1), and again no fee decreases. Indeed if $v=U_1(t)$ before replacement, $p=U_2(t)$ and $b=U_2(t+1)$, the change is
$$
                          (b-v)(b+v-p)\ge0 .
$$
Here $b\ge\max(v,p)$. Use reversal and complementation for the other end, which uses disjoint fee terms even at $m=3$. One may enlarge the fixed radius by a bounded amount for these operations. For either change we can take the original set of possible rows sufficiently large and constant tails beyond it, as in PairSteps §3. At saturation every new list is saturated, and every minimizing assignment on a positive-length event at the new list counts only rows whose fees are unchanged. Indeed the costs are nondecreasing, and every positive-length minimum stays fixed.

## 2. Translated staircases

Call a chain translated if on its blocks
$$
                       U_i(t)=x_{t+1-i}\quad(1\le i\le m)         \tag{3}
$$
for a weakly increasing list from zero to one with constant tails. This is equivalent to equality in every second comparison of (1). For $m=3$ it always holds after (2), with $x_t=U_2(t+1)$. For $m=2$ the construction of PairSteps §3 gives (3).

**Theorem 1.** Fix a finite radius, $m\ge2$, and the other finite list bounds as in PairSteps. At saturation there are only finitely many translated staircases, with algebraic entries. If $x_s>x_{s-1}$ then at least one of the $m-1$ blocks
$$
                          s,s+1,\ldots,s+m-2                      \tag{4}
$$
is counted in some minimizing assignment on a positive-length event. We include counting the reflection of a block as counting it. Other chains may have arbitrary admissible profiles, and there is no lower bound on the weights in a contact equilibrium.

**Proof.** Suppose no block in (4) is counted as required. Keep $x_j$ for $j\ge s$ and raise earlier values by small amounts. We will pay for all rows strictly before $s$ and add a positive path there. No change reaches block $s+m-1$ or beyond.

Let $s_1$ be the first positive step index, meaning the least $j$ with $x_j>0$. Put $x'_{s_1-1}=\epsilon>0$. Use $x'_{j-1}=(x'_j)^2/8$ backwards to an earlier fixed cutoff, before which put zeros. On these blocks with $b=x'_j>0$ the second entry is at most $b^2/8$, and the last at most $b^2/8$. The new fee is at least
$$
             \tfrac12\left[b^2+(b-b^2/8)^2-2b^2/8\right]>0
$$
by retaining the first and second squares and using the last one. Thus an arbitrarily early positive path can be provided by choosing the cutoff first, as in [PairSteps §2](PairSteps.md). The possible changes of high and low comparisons beyond the original radius are dealt with by extracting the finitely many extra comparisons on the regular approach.

For $s_1\le j<s$ use $x'_j=x_j+K_j\epsilon$. The derivative of the block $j$ fee in its first variable $x_j$ is $2x_j-x_{j-1}\ge x_j>0$. Later variables do not occur. Choose increasing positive constants successively, with $K_{s_1-1}=1$, so this derivative times $K_j$ exceeds twice the sum of the preceding $m-1$ constants, taking each earlier than $s_1-1$ as one for this bound. This pays for all the earlier changes since the other partial derivatives have absolute value at most two. Convexity suffices. All altered entries remain ordered for sufficiently small $\epsilon$, using the strict step at $s$.

The changes on (4) have size $O(\epsilon)$. Charging this as a negative fee correction there and on the reflected rows cannot lower the limiting value, by the fixed slack for every assignment counting any of them on a positive-length event. With this correction in place the extra path yields a fixed improvement for fixed small $\epsilon$, a contradiction by PairSteps §§1–3. This proves the incidence assertion.

For finiteness use the argument of PairSteps Theorem 3 on the polytope with the linear restrictions (3). If any staircase coordinate moves on a differentiable semialgebraic arc of saturated laws with fixed active lists, take the first coordinate $x_s$ with nonzero derivative at a regular parameter where the chosen coordinate parametrizes the arc. Necessarily $x_s>x_{s-1}$. Every row in (4) contains $x_s$. Every active cost counting any such row has positive second derivative along the straight tangent, since the endpoint variations of the row are zero and an internal variation is nonzero. The first derivatives of all active costs are zero by [CutValues Theorem 1](CutValues.md) on the positive lengths. Thus a sufficiently short straight movement preserves all minima and erases all minimizing assignments meeting (4). The strict step persists, a contradiction. Finiteness and algebraicity follow as in PairSteps §3, using a vertex of the angle slice for the finiteness assertion. $\square$

## 3. What is preserved in the original law?

For a three-column chain let $p_t$ be the middle entry of the selected row in block $t$ before (2). The staircase in (3) has $x_{t-1}=p_t$. Thus the selected middle entries in the original saturated law already belong to a finite list. In a single-row block this determines its whole middle entry. In particular if all links across the nonconstant rows and their neighboring blocks are low then the entire middle column has just finitely many possible laws.

There is a further restriction at every block with two rows. With $a=p_{t-1}$ and $b=p_{t+1}$ let $M_t$ be the larger of the two original fees. Let $l_t,r_t$ be the two original middle entries in order. If $l_t<r_t$, then
$$
 \begin{split}
      M_t&=\max\{H(l_t),H(r_t)\}=H(p_t),\\
      H(x)&=\tfrac12\big(b^2+(b-x)^2+(x-a)^2+(1-a)^2-1\big).    \tag{5}
 \end{split}
$$
Indeed $[l_t,r_t]\subset[a,b]$. For any $x$ in this interval replace the chosen middle value in this block by $x$, and use (2) on the entire chain. The modified middle sequence stays ordered. The new outer values in **all** blocks still improve or preserve the fees of their original selected rows when their middles do not change. In the preceding block the new first coordinate is $x$, at least its original first coordinate and at least its middle by the comparisons across the boundary. Use the reversed argument in the following block. In the block itself the fee is $H(x)$. So every $x$ in the interval with $H(x)\ge M_t$ gives a translated saturated law. By Theorem 1 the set of such $x$ is finite. A strict inequality anywhere on this nondegenerate interval is therefore impossible. We already have $H(p_t)\ge M_t$, giving (5). In particular the selected row has equality in both end comparisons (2).

In the actual logarithmic band use Lemma 1 of PairSteps. All the above statements for the middle column give approximations to cumulative entries with error $O(1/W)$ on the fixed lists. The actual entries here refer to the law selected by StepRecovery. In each two-row block one middle entry can remain undetermined. Replacing **both** by the selected value costs at most
$$
                  \sum_t (r_t-l_t)+O(1/W)\le 1+O(1/W)
$$
in the absolute error of the middle mean offset, by monotonicity (use $r_t=l_t$ on singleton blocks). Without a two-row block with different middle values, the error is $O(1/W)$ and the normalized price error is $O(1/k)$. This conclusion includes arbitrarily precise strict competitors for the right trace as in PairSteps §1. The analogous bound holds on each inner column if the reduction of an arbitrary chain is translated, by (1)–(3) and the same summation.

The incidence assertion does not say that every block is counted. In a chain of length at least four the two ends in (2) can be saturated while an inner inequality remains strict. For instance one nonconstant four-column row $(1,0,1,0)$ with zeros before and ones after satisfies (1)–(2). Its fee is two. A single translated staircase cannot give that fee, since $U_1\ge\ldots\ge U_m$ and the descending differences have sum at most one. This example only concerns feasible laws. The proof has not excluded such patterns from competing optimal lists. Nor have we fixed both original end columns by the fee-increasing reduction.

## Checks

Run
~~~sh
python3 -B scripts/peak_paths/shift_chains.py
~~~
The integer checks include compressing two-row blocks, the end replacements, the three-column reduction, and strict inequalities on perturbing translated staircases. These checks are independent of the limiting optimization and do not certify any particular list as maximizing.

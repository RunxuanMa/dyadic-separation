# From attained scores to jumps · 从得分覆盖到真跳跃

From the repository root with the repository's Lean toolchain and Mathlib, run

~~~sh
bash papers/paths/lean/check.sh
~~~

The script builds the imported target, checks the local files with warnings treated as errors, then prints the axioms of four theorems. The lemmas use the existing definitions of the square optimum, its strict right trace, the event count and the norm $-39$ orbit.

[ScoreCover](ScoreCover.lean) proves the following inequality without assuming that an optimum can be followed through a switch. Let $0<a<b<T_n$. Cover all $F_n(t)$ with $a<t<b$ by $N$ closed intervals of total length $L$. For every $\eta\ge0$,
$$
 F_n(a+)-F_n(b)
 \le L + N\eta +
 \sum_{\substack{a<t<b\\F_n(t)-F_n(t+)>\eta}}
                             (F_n(t)-F_n(t+)).
$$
Take any intermediate level and the **last** spacing where the optimum is at least that level. Upper semicontinuity gives attainment. The strict trace places the level between the value and its right limit. Enlarge every score interval downwards by $\eta$. The enlarged intervals together with the larger jump gaps cover every intermediate level. This proves the inequality by a finite closed cover estimate. The use of $a+$ keeps all counted jumps strictly interior to the specified window.

[WholePeak §7](../WholePeak.md) gives, eventually, a loss strictly larger than $4/25$, a cover with $L\le 1/2000$ and $N\le .00149k$, and a jump cap $C/k$. These are exactly the data of `ScoreCover.Window`. Thus jumps strictly larger than $100/k$ in that open interval have total size greater than $1/100$ and there are more than $k/(100C)$ of them. The sequence and unboundedness implications are proved in Lean. [PellWindow](PellWindow.lean) uses [Orbit](../../square/lean/Orbit.lean) to verify the residues $2,3\bmod4$ and $\sqrt{n_j}\le 2k_j$. Under the same analytic input it proves a lower bound on $J(n_j)$ by $\sqrt{n_j}/(200C)$ and unboundedness in both residue classes.

[SplitPenalty](../../square/lean/SplitPenalty.lean) proves separate algebraic parts of [the first split construction](../../square/SplitPeaks.md), including the triple compensation estimate and short cut identities.

**Scope.** The existence of the indicated covers, the score and separation estimates for the actual configurations, and the finite extremal certificate are outside these Lean files. In particular the statements taking a window hypothesis are implications. The full proof in the linked research notes combines analytic arguments and integer verifications.

中文说明。上式中 $L$ 是得分覆盖的总长度，$N$ 是区间个数。取每个中间得分最后一次能达到或超过它的间距，利用上半连续性和严格右迹，把它放入一个向下加宽的得分区间，或者一个大于阈值的真跳跃缺口。形式化使用项目中实际的最优值和跳点定义。取 $\eta=100/k$ 后，Lean 核验了从有限覆盖数据到跳幅和、跳点个数、平方根下界以及两个剩余类无界的推论。覆盖数据来自解析证明。这里没有把全局几何证明或整数证书声称为已经过 Lean 验证。

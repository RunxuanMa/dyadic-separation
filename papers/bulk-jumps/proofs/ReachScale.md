
# 一次有限替换的得分下界及更长的阻挡路径

把 [DepthError](DepthError.md) 用在**未假设最优**的受方，可以在第一次替换前就配对。少量远配即使要跨越整个点团，也只损失一次直径因子。本节不需要把真实距离和近似成连续势。

## 1. 阻挡闭包

沿用 [ReachReset §1](ReachReset.md) 的有向关系，墙距、尺度、$F,\theta$ 假设及物理坐标 $(x,\alpha y)$。$S$ 为任意闭合的有限点团，含非锚，$A$ 为其中非锚，$R=10+\operatorname{diam} S$。只对 $A$ 记
$$
 W=10+\operatorname{osc}_A x,\qquad H=10+\operatorname{osc}_A y,\qquad
 R_A=10+\operatorname{diam} A .
$$
在 $A$ 中某个点作力的比较，即取 $X_*\in A$。所有直径均为物理距离。

**定理 1。** 存在 $c,C>0$。只要
$$
         h W H\le c,\qquad
                 \theta R_A+R_A^2/m\le c,                        \tag{1}
$$
就有一次同点数、同物理间距的实际替换 $Y$，使
$$
 \boxed{\quad
 \frac{\ell}{n}(S_\ell(Y)-S_\ell(X))
      \ge c\sum_{i\in S} e_i-C\left(hWH^2+\sqrt h\,\#S\right) .\quad}       \tag{2}
$$
替换只动 $S$。特别是在闭值全局最优者上，离格量的绝对和至多为右端括号乘常数。$S$ 可以有任意多层锚，只要不碰墙。若 $X_*\in S$ 任取，可将 (1) 的第二式换成 $(\theta+R/m)R_A\le c$。

**证明。** 置 $Q_*=T+C_0 hWH^2$ 如 [BlockedDepth](BlockedDepth.md)。选 [DepthError §4](DepthError.md) 的那一组 $B_*$ 和配对，得到
$$
             \sum_{i\in A} e_i\le C Q_*,\qquad
             \sum_{i\in A}|X_i-P_i|\le C R_A Q_* .
$$
第二式用到配距最大值不超过 $R_A$，因为每个入选格位距 $A$ 小于一。纵深差总和正好是 $T$。按 ReachReset §2 将所有被选格位和 $S$ 内锚的最近格位一同移 $(0,5\sqrt h)$，可行性由闭合性保证。锚只需按力模至多一计费。由距离和的凸性、非锚处的力振幅 $O(R_A/m)$ 和力方向假设，
$$
 \frac{\ell}{n}(S_\ell(Y)-S_\ell(X))
   \ge F\alpha T-C\big((\theta+R_A/m)R_A Q_*+\sqrt h\,\#S\big).
$$
取 (1) 中常数小，将 $T=Q_*-C_0hWH^2$ 代回。因 $F\ge c_0$ 且 $F\le 1+\theta$，保留正倍数 $Q_*$。锚的离格和至多 $h\,\# S$。得 (2)。若 $X_*$ 任取，用从该点出发的力振幅即可。$\square$

**推论 2。** 在 [ReachReset (5)](ReachReset.md) 对应的固定正孔带，取距晶向切点为 $\rho$（单位正方形坐标）的实际点 $X_*$。在闭值全局最优者上若 $e_*\ge\zeta>0$，从该点出发，任意充分小 $0\le h<\zeta$ 下的可达集满足
$$
             R\ge c_\zeta\min\{h^{-1/4},\rho^{-1},\sqrt m\}.        \tag{3}
$$
零的负幂取无穷。若不然，则 $S$ 离墙至少三，(1) 由 $\theta\le C(\rho+1/m)$ 成立，(2) 的损失由 $C(hR^3+\sqrt h R^2)$ 控制。取 $c_\zeta$ 小，得到严格改进。若 $\rho$ 超出固定小邻域，只需再减小常数，利用 $R\ge10$。

当 (3) 右端趋于无穷，取该右端的充分小固定倍 $r$。若起点距连续孔边的物理距离至多 $r/100$，则在其 $2r$ 邻域内有至少 $c' r$ 个 $e_i>h$ 的不同点，均在同一条简单有向路上。证明与 [ReachReset (7)](ReachReset.md) 一致，$r^2/m=O(1)$ 足够。比如 $\rho\le m^{-.01},\ h=m^{-.05}$ 时下界提高至 $c m^{.01}$。当 $\rho\le m^{-1/2}$ 且 $h=0$ 时达到 $c\sqrt m$，此时微小非零离格也算，不可改称有宏观错位的点。

事实上，从 (2) 还可在 $h=0$ 时排除任意小但非零离格点在 (1) 范围内闭合。若一个正反向功的接触要求 $e_i>1/3$，(3) 对此端适用。**没有**从补位有向路推得该路上原有接触或实际受力。这些结论逐个受方成立，因而对 [NineGrids](NineGrids.md) 的同时选择也成立，不使用不同窗口的得分相等。

## 2. 梯形的任意层数版

沿用 [CapReset 定理 1](CapReset.md) 的梯形、外圈和方向条件。假设平移后模板留在方形内，例如 $0\le d\le1$。仍有 $N$ 个内部原点，$B=L+a$。把该文 (3) 换成
$$
                           \eta B\le c .
$$
则未要求最优性时，存在一个模板末排选择及配对，使
$$
 \frac{\ell}{n}(S_\ell(Y)-S_\ell(X))
     \ \ge\ c\sum_{i\in A}\min(1,|X_i-P_i|)-C N(d+\epsilon).       \tag{4}
$$
这里 $P_i$ 是平移前的模板位置。因而闭值全局最优者至多有 $O(N(d+\epsilon))$ 个点不能在 $.01$ 内与格点配对，其余点配距和也为 $O(N(d+\epsilon))$。若 $N(d+\epsilon)$ 足够小，则恢复全体配对，且 (4) 可去截断。

证明沿用 CapReset §2 的周期填充。由 (5) 及 DepthError (1)，填充后截断配距总和 $O(Q)$，其中 $Q=T_A+O(\epsilon N)$。撤销横向伸展和上移后只需另付 $O(\epsilon N)$，因周期内点数 $O(N)$。配距原本小于 $.005$ 的补点必配给自身格位，而近配原点由 CapReset (1) 不能配到斜边以外的格位。这里 $\epsilon$ 取充分小，使用距边第一外格的横向间隙至少 $.9-O(.01)$。所以前 $a-1$ 排未获近配的模板格位至多 $O(Q+\epsilon N)$ 个，末排若近配超过 $b$，可去掉多出的不超过这个数的配对。任意补全后截断配距和 $O(Q+\epsilon N)$。最大配距 $O(B)$，故在 CapReset (7) 中实付力方向误差至多 $C\eta B(Q+\epsilon N)+\eta Nd$。吸收 $Q$ 得 (4)。$\square$

(4) 的最后一句只在最优性下去截断。对非最优者也可以在 $Q+\epsilon N$ 足够小时去截断。实际外圈若有缺口，应先检查第 1 节的闭合条件，不可把周围所缺的格点直接当作锚。

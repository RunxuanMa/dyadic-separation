# 离散竞争者的二值窗口

本节给出一个直接用有限和的证明，对应 [Binary.lean](lean/Binary.lean)。它利用得分上界，绕过区分高、低两个峰值的极限论证。假设已经给定满足 [Challenger](lean/Challenger.lean) 的周期函数，常数 $B\ge100$ 固定。严格增距构型在成功匹配后给出这样的函数。匹配和精细定位是另外的步骤。

这里 $N=2Mk$，$Y=X-1$，$Y^2\equiv1\pmod N$，$Y/N\to(9+\sqrt3)/39$。写
$$
 x_i=f(i+1)-f(i)+4A/N,\quad
 H_i=\sum_{r=0}^{Y-1} x_{i+r}-A,\quad L_i=H_i+x_{i+Y},
 \qquad G_i=\theta H_i(A-H_i).
$$
其中 $9.92\le A\le9.94$，$5\le\theta\le5.64$。横线表示整周期均值，$u^-=\max(-u,0)$。一切小量对固定 $B$ 一致。结论是
$$
 \sum_i x_i^-=o(1),\qquad
 \overline{|G|}=o(1)\quad\text{若}\quad E(f)=\sum_i R(i)x_i\le D
$$
对任意固定 $D$ 成立。特别地，短窗质量到 $\{A,2A\}$ 的距离均值为 $o(1)$。$R$ 是[离散得分与最低值的差](FiniteMinimum.md)。

## 1. 水平不等式

[点态估计](lean/ProfileBounds.lean)给出
$$
 G_{Yi}\le N x_i+100B|x_i|,\qquad
 N(L_i+L_{Yi})\ge-500B^2
$$
第二式只需用于 $M\nmid i+1$ 且 $k\nmid i$ 的行。第一式给出 $\sum_i |x_i|\le1000B^2$，所以 $H,L,G$ 的周期总变差均一致有界。各自绝对值也一致有界。

两个负部 $L_i^-,L_{Yi}^-$ 的乘积在普通行至多 $1500B^3/N$。例外行占比趋零。[混合估计](lean/Mix.lean)给出 $\overline{L^-}^2=o(1)$，因为指标 $i$ 与 $Yi$ 上的两个有界变差因子乘积的均值等于各自均值之积加 $o(1)$。再用 $\sum_i|L_i-H_i|=O(1)$ 得到 $\overline{H^-}=o(1)$，见 [RowMean](lean/RowMean.lean)。

## 2. 所有区间的下界与负部收缩

设 $I$ 为任意一段连续指标，$|I|\le N$。把第一式在 $I$ 上求和，由[区间混合](lean/Segments.lean)得
$$
 \sum_{i\in I} x_i \ge |I|\,\overline G/N-o(1).
$$
三个相邻短窗外余下的区间长度是 $N-3Y\le0.175N$。用 $\sum_i x_i=4A$ 及上式，记 $d=(\overline G)^-$，得到
$$
 H_i\le A+0.175d+H_{i+Y}^-+H_{i+2Y}^-+o(1).
$$
令 $b=0.175\theta d$。$H_i\ge0$ 时直接乘以 $\theta H_i$，$H_i<0$ 时利用 $|H_i|\le3B,d\le100B^2$，合并得
$$
 G_i^-\le b H_i+200B^2(H_i^-+H_{i+Y}^-+H_{i+2Y}^-)+o(1).
$$
关键在于 $\overline H\le1.002$，故
$$
 b\overline H \le 0.175\cdot5.64\cdot1.002\,d\le 0.99\,\overline{G^-}.
$$
这给出 $\overline{G^-}=o(1)$。由 $Y$ 的乘法是置换和第一式得到 $\sum_i x_i^-=o(1)$。这两步都不需要得分假设。见 [WindowLower](lean/WindowLower.lean) 和 [Contraction](lean/Contraction.lean)。

## 3. 用得分排除正惩罚

令 $d_*=\overline R$。[跨墙斜率估计](lean/Depth.lean)给出 $d_*\to\infty$，且 $\max R=o(N)$。横步二阶差分一致有界，分部求和得
$$
 \sum_i(R(i+X)-R(i))^2\le 10^5 N d_*.
$$
从而 $\sum_i|R(i+X)-R(i)|=o(Nd_*)$。因 $YX\equiv X\pmod N$，[带权混合](lean/CostMix.lean)给出
$$
 \sum_i R(i)G_{Yi}= N d_* \big(\overline G+o(1)\big).
$$
另一方面，第一式乘 $R(i)$ 再求和，所得上界至多 $N D+100B\max R\sum_i|x_i|$。故 $\overline G\le o(1)$，与第 2 节合并即得 $\overline{|G|}=o(1)$。见 [MeanLoss](lean/MeanLoss.lean)。

## 4. 从窗口到四个位置

下面仍直接针对有限网格，见 [ModMass](lean/ModMass.lean) 至 [GapBound](lean/GapBound.lean)。定义
$$
 F(i)=f(i)+4Ai/N,\qquad \rho(u)=\min_{q\in\mathbb Z}|u-qA|,\qquad
 d(t)=\sum_{i\bmod N}\rho(F(i+t)-F(i)).
$$
则 $F(i+N)=F(i)+4A$。由三角不等式，$|d(t+1)-d(t)|\le\sum|x_i|=O(1)$，而第 3 节给出 $|d(t+Y)-d(t)|\le\sum|G_i|=o(N)$。$d$ 本身以 $N$ 为周期。任给正数 $\delta$，各相位都可以先走有界步数的正反 $Y$，再走至多 $\delta N$ 个单步到达。这由无理极限及[有限覆盖](lean/PhaseCover.lean)得到。因此一致地 $d(t)=o(N)$。交换两重求和次序，得到某个 $b=F(i_0)$ 使得 $\sum_i \rho(F(i)-b)=o(N)$。

取 $U(i)=\max_{i-N<l\le i} F(l)$。平移一格时丢掉的左端项由新右端项加上整周期增长量取代。因而 $U$ 单调不减，且 $0\le U(i)-F(i)\le\sum x_i^-=o(1)$。把 $(U(i)-b)/A$ 四舍五入为整数 $q(i)$，则 $q$ 单调，$q(i+N)=q(i)+4$。余量 $w(i)=F(i)-b-Aq(i)$ 满足
$$
 \sum_i |w(i)|=o(N),\qquad |w(i)|\le A/2+\sum x_i^-.
$$

令 $c_n$ 为 $q(i)\le n$ 的最后一个整数下标。有 $c_{n+4}=c_n+N$。若 $c_{n+1}-c_n>Y$，则 $c_n<i\le c_{n+1}-Y$ 上 $q(i+Y)=q(i)$，从而
$$
 A\le |w(i+Y)|+|w(i)|+H_i^- .
$$
求和得 $c_{n+1}-c_n\le Y+o(N)$。其余三个间隔也满足同一上界，故每个间隔至少 $N-3Y-o(N)$。特别地，每周期恰有四个不同的跨层位置。这还不提供有界整数步数的定位。

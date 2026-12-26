# 用离散最小值比较相邻试算得分

这部分证明把[有限格方程](FiniteFour.md)中的相邻两项估计进一步归约到几何匹配和质量定位。原函数最小值附近所需的离墙与平坦性质可以直接在有限网格上证明。此处的 Lean 归约仍有前提。

## 1. 有符号展开

固定[曲率证明](FiniteCurvature.md)的参数和试算构型。令
$$
 G(m)=-k\,\operatorname{work}(Y(m))=\lambda F(m),\qquad
 G_*=\min_m G(m),\qquad R(m)=G(m)-G_* .
$$
这里 $\operatorname{work}$ 为关于参考格的得分一阶变分。$G$ 的周期为 $N/2$，满足 $G(-1-m)=G(m)$，整周期均值为零。

设与格点匹配后的构型为 $Y$。恢复边界点的法向坐标，切向坐标仍取 $Y$ 的值。把所得构型按奇的 $N$ 周期函数 $f$ 表示为 $Y_f$，采用 [Placement](lean/Placement.lean) 的位移坐标。记
$$
 x_i=f(i+1)-f(i)+4A/N,\qquad E(f)=\sum_{i\bmod N}x_iR(i).
$$
[分部求和](lean/Density.lean)得到 $\sum_i x_i f_i^{\rm trial}(z)=2A(f(z)+f(z+N/2))$。半周期平移对应水平中线反射，故[一阶得分](lean/DualScore.lean)满足
$$
 E(f)=4A(-k\,\operatorname{work}(Y_f)-G_*).
$$
边界法向恢复使一阶得分不减，所以 $E(f)$ 小的情形最值得关注。这里没有假定 $x_i\ge0$。

## 2. 近最小值

[差分式](lean/Fiber.lean)给出 $G(m)-G(m-1)$ 等于 $\lambda$ 乘以若干目标上的投影和。目标的横纵坐标分别同余于 $m$ 模 $M,k$，均在闭矩形内。内点只有一个目标，墙和角有两个或四个。全局有
$$
 |G(m)-G(m-1)|\le 3200,\qquad
 |G(m+X)+G(m-X)-2G(m)|\le 10^5 .
$$
因此从最低点出发，走有界次正反横步仍有 $R=O(1)$。由于 $X/N$ 趋于无理数 $z$，对任意 $\epsilon>0$，从最低点走仅依赖于 $\epsilon$ 的有界次横步，再走不超过 $\epsilon N$ 次正斜步，即可到达任意位置。故 $\max R=o(N)$。同时存在固定 $C_0$，使每个充分大网格上都能找到
$$
 N-3X\le 2m\le X,\qquad R(m)+R(m+X)\le C_0 .
$$
取相位目标 $N/8$，保留最后一段正斜步之前的位置即可。见 [Minimum](lean/Minimum.lean)。

为了控制墙，用每个指标在半开矩形内的唯一代表计算辅助斜率 $L_m$。内点有 $L_m=G(m)-G(m-1)$。用[端点范数差](lean/Radial.lean)替代每个投影和，误差乘 $\lambda$ 后一致趋零。从 $(m\bmod M,m\bmod k)$ 前进 $(1,1)$ 时，先保留闭矩形的右端与上端。再绕回半开矩形时，切向模型分量不变，法向分量减小。具体地，[WallJump](lean/WallJump.lean)给出对任意固定 $\delta>0$，最终有
$$
 L_{m+1}-L_m\le\delta-4\mathbf1_{\{M\mid m+1\ \text{或}\ k\mid m+1\}} .
$$
取正整数 $q\le\min(M,k)$。每段 $q$ 步至多各遇到一次横墙和竖墙。向两侧分别求和，[SlopeSum](lean/SlopeSum.lean)得
$$
 q|L_m|\le R(m)+8000+q^2\delta .
$$
给定 $C$，先取 $q$ 大再取 $\delta$ 小，得到 $L_m\to0$ 在 $R(m)\le C$ 上一致成立。任意有界步数内仍有 $R=O(1)$，由跨墙的固定降幅，这些点最终远离任意固定墙带。由此对任意 $\epsilon>0$ 最终有
$$
 R(m)\le C\quad\Longrightarrow\quad R(m)-R(u)\le\epsilon |u-m|
 \qquad(u\in\mathbb Z).
$$
只需检验 $|u-m|\le C/\epsilon$ 的情形。见 [Flat](lean/Flat.lean)。

## 3. 从质量定位到得分

若 $E(f)\ge20 C_0$，第 2 节的相邻两个位置已经满足比较要求。对其余构型，假设下列[定位条件](lean/Clusters.lean)以某个固定整数 $B\ge0$ 成立。

* 有整数 $m$ 满足 $N-3X-B\le 2m\le X+B$。
* 可写 $x=u+v+r$，其中 $u,v$ 非负且各有总质量 $2A$，$N\sum_i|r_i|\le B$。
* 对 $u,v$ 分别选取中心 $m,m+X$。每一项可按周期或反射 $i\mapsto-1-i$ 选取代表。相对相应中心的绝对一阶矩各不超过 $B$。

由 $\max R=o(N)$ 可舍去残差，代价为 $o(1)$。再用全局差分界和一阶矩，得 $R(m)+R(m+X)=O(1)$。于是可以用第 2 节最后的估计代替全局差分界，得到
$$
 2A(R(m)+R(m+X))-E(f)\le o(1).
$$
同时满足离墙条件。[Restoration](lean/Restoration.lean)把这项比较接入任意实际竞争者的泰勒上界及严格跳跃判据。

**形式化尚缺的部分。** 对所有严格增距构型，需要证明允许重标和方形对称后的逐点距离为 $O(k^{-3})$（单位方形），以及对每个固定上界 $E(f)\le C$ 的构型证明上述定位条件。后一项包括排除低峰分支、四团集中及至少一对中心的间隔离实际横步仅有界个整数步。对应的现有解析证明见[整体匹配](SurfaceMatching.md)、[两峰](TwoPeaks.md)、[四原子间隔](PeakSeparation.md)和[有限定位](PeakLocalization.md)。

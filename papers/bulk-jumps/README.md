# 固定中央孔、连续下折与真跳分离

本目录为独立研究分支 `research/bulk-jumps`，几何输入以 `bbeec0a` 为基线。以下是研究证明稿，可按链接逐步审查。没有把局部极值、极限不连续或候选构型计作有限点数的全局真跳。

## 最主要的结果

记 $F_n(t)$ 是单位正方形中最小间距至少为 $t$ 的 $n$ 点最大无序欧氏距离和。$J(n)$ 数内部真跳，$K(n)$ 数连续向下折点，$V(n)$ 只数其中右导数为 $-\infty$ 的点。详见[结果与量词](Results.md)。

* [平方根折点](proofs/RootTurns.md)给出 $V(n)\to\infty$，故 $K(n)\to\infty$，沿全部整数成立。每个给定的固定正整数 $r$ 和每个充分大的 $n$，都可在指定的接近饱和但有固定正孔的密度带内找到 $r$ 个不同的 $t=1/m$。各点的平方根损失系数为 $\Theta_r(n^2)$。
* [连续损失](proofs/ContinuousTurns.md)给出这些点各自都有宽度 $\asymp_r n^{-2}$ 的无跳窗口，窗口中的实际下降为 $\asymp_r n$。若先固定 $m^2-3q^2=1$ 的网格，窗口可同时覆盖整带 $\Theta(m^2)$ 个点数，累计纯连续损失 $\asymp m^4$。
* [统一急降](proofs/UniformWindows.md)与[排高表临界值](proofs/TableThreshold.md)研究更深的另一个窗口。在适当的固定带上，单个点数的实际下降至少为 $(1-o(1))n m^{1-\epsilon}$，覆盖整带整数。这里 $1.2880981976<E_*\le1.298125$。尚未分离该窗口的连续份额。当前没有由本目录证明的 $A(X)$ 新下界。

## 证明顺序

1. [自由边指定相位的拼接](proofs/RegisteredEdge.md)、[外部逐点位移界](proofs/NoBubbles.md)和[固定空洞带比较](proofs/BulkComparison.md)给出整数压缩开始时、所有实际全局最优者的外部位移极限。分组缺数论证见[有界错配时的得分第 4 节](proofs/BoundedScore.md)。
2. [穿过孔的截段功估计](proofs/SlitWork.md)排除带竖向反力的自应力。[连续下折](proofs/ContinuousTurns.md)将平均下降与无跳结论相连。
3. [精确贴墙带](proofs/PinnedStrip.md)将底、顶附近的小位移压为严格零。[平方根折点](proofs/RootTurns.md)辨认所有强制接触，定位下折并给出系数双边界。

## 其他研究路线可复用的部分

| 输入 | 可使用的结论 |
| --- | --- |
| 任意方形内的实际单位接触平衡 | [整数步数与压力](proofs/IntegerPaths.md)把压力分成最短跨墙链和由竖力控制的余项，允许等高力偶 |
| 完整的微扰三角网，或可以补回这样的整网 | [竖向归一化](proofs/VerticalWork.md)给正负压缩两侧的力比限制 |
| $m>\alpha k$，$m(m-\alpha k)$ 保持在正紧区间，取较大奇偶类的全部标号数 | [整网推论](proofs/FullTransfer.md)排除 $1/m$ 及其左侧小区间的真跳，并给 $1/m$ 的精确折点类型 |
| 孔面积趋零，$mg$ 保持在正紧区间 | [有界错配时的得分](proofs/BoundedScore.md)给前沿得分的常数级比较 |

后三项都不能无条件移至另一符号的错配。特别地，固定正孔结论未经补证不能用于孔面积趋零时的应力集中。

[仍未解决的问题](Open.md)与[计算证书](certificates/README.md)分开保存。解析证明并未由证明助手端到端验证。

# 给主线的交叉核对说明

本目录位于独立分支 **research/bulk-jumps**，外部几何输入以提交 bbeec0a 为准。结论均为解析研究稿，尚未端到端形式化。以下按主线最方便复用的顺序列出。

## 一、真实可行端点

记 $\alpha=\sqrt3/2,\ g=m-\alpha k$。若 $0<g\le m^{-\epsilon}$，令 $N=\lceil(2m+1)(k+1)/2\rceil$。[VacancyWindow 定理 1](proofs/VacancyWindow.md) 给出
$$
  \frac{2(m-1/T_n)}{g^2}=E_*+o(1)
                    \qquad (N-m^{1-\epsilon}\le n\le N)
$$
在整段整数上一致。这里 $T_n$ 是允许任意构型的最大间距。[TableRecursion](proofs/TableRecursion.md) 给出
$$
   1.2913021019141568998<E_*=D(\sqrt3)\le1.2958203125.
$$
特别地，$m^2-3q^2=1,\ k=2q$ 时，$m^4(T_n-1/m)\to E_*/8$。当前得到首项修正，尚未决定不同缺位数有无完全相同的半径。

最短复核路径是 [LatticePhases 第 5 节](../paths/LatticePhases.md) 的无权缺陷估计，加 [VacancyWindow 引理 2](proofs/VacancyWindow.md) 的反向求积。由任一近容量可行者删去物理方心附近 $O(m)$ 点，就有 $a\le1$ 且得分亏损 $d=O(1+(P(\ell)-n)_+)$ 的子构型。对该子构型使用 [RowClocks 第 2 节](../paths/RowClocks.md) 与 [TableThreshold](proofs/TableThreshold.md)。构造方向只需提升整网后任意删点。$N$ 处另有 [FullEndpoint](proofs/FullEndpoint.md) 的完整匹配证明，$mg\asymp1$ 时给 $E_N^{\rm end}\le E_*+O(m^{-1/5})$。

## 二、整数宽度上的确定性连续损失

当 $0<c_0\le mg\le C_0$ 且点数恰为 $N$，[FullTransfer](proofs/FullTransfer.md) 排除 $m\le1/t\le m+C_1/m^2$ 内的真跳。在 $t=1/m$，全部全局最优者的删除深度为一，得分右损失是 $A_{N,m}\sqrt h+o(\sqrt h)$，其中 $A_{N,m}\asymp N^2$。这个位置是内部连续下折。它与上节的端点相距约 $E_* g^2/(2m^2)$。本节结论不需要固定正孔的自由边拼接。

* [IntegerPaths](proofs/IntegerPaths.md) 适用于任意实际接触平衡，给出最短贯穿链及余力估计。它还允许等高的竖向力偶，无需整网。
* [VerticalWork](proofs/VerticalWork.md) 对完整或可行补全的三角网，在 $\sigma=m-1/t=O(g^2)$ 下给 $B_y\le C[F+(\sigma_+/g+\sqrt{\sigma_+/m})B_x]$。须按该文定义取力和。不可把最优化中的未知缺陷直接补满。
* [PinnedStrip](proofs/PinnedStrip.md) 把墙边的渐近小误差压成精确的直排。配合[删除深度与速度检验](proofs/RootTurns.md)，可区分有自应力、出现真跳和平方根损失。

特别注意，$g<0$ 时没有本节的同型结论，$M$ 奇数的半步宽度也不在范围内。第一节有一条负错配在整数宽度上的容量排除，不涉及负错配侧的相位跳跃。

## 三、普通点数和论文 V

固定 $a_0\le \alpha n/m^2\le a_1$，面积带足够近一但 $a_1<1$。$mg$ 仍在正紧区间。[RootTurns](proofs/RootTurns.md) 给出同一 $1/m$ 的平方根下折。[SlitWork](proofs/SlitWork.md) 用穿过固定正孔的局部截段代替整网。由移位连分数选择，对所有充分大的整数 $n$，任意给定的有限个这样的间距都能同时找到。因此若 $V(n)$ 只数连续且右导数为负无穷的下折，便有
$$
                            K(n)\ge V(n)\longrightarrow\infty .
$$
这条结论针对[论文 V](../jumps/paperV-body.tex)的 $K$ 无界问题。长依赖部分建议先核对 [RegisteredEdge](proofs/RegisteredEdge.md) 到 [BulkComparison](proofs/BulkComparison.md) 的匹配与局部替换，再核对 SlitWork 的尾段功。[ForcedStrip](proofs/ForcedStrip.md) 和 [UniformOpening](proofs/UniformOpening.md) 的一致子尺度估计可分开复核，$K$ 无界不依赖这两篇。

## 四、真跳方面的实际缺口

固定正孔带的深急降尚无起始真跳。[Marginal 第 4 节](proofs/Marginal.md) 给出一个可用条件，若在其近共振窗口上跳前亏损为 $O(n)$，单次跳幅至少 $cn$，那么同一间距的真跳可传给半宽远大于 $\sqrt n$ 的一段整数。这一结论需要固定正孔。主线若已有趋零孔、趋零跳幅的序列，不能直接作为这里的起始点。当前本分支没有新增 $A(X)$ 的无条件下界。

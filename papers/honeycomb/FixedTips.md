# 第七宽度下消去最短链的孔尖项，体力足够小时的固定尺度证明

[FullWall](FullWall.md) 的余项 $\mathcal T$ 可以在体力较小的情形直接处理。这里把整个孔尖取在固定矩形里，省去为了把体力指数降到 $.111$ 所需的多层估计。尤其适用于非负自应力。证明用副分支的局部定理，不把 [AllTips](../bulk-jumps/proofs/AllTips.md) 的小孔范围自动延长到 $R_7$。

## 1. 定理和归一化

沿用 [RayTransfer §1](../bulk-jumps/proofs/RayTransfer.md) 第七宽度邻域的第一重序列。真实闭值全局最优、亏损有界、固定孔外紧集完整匹配，$mg\to G\in(0,\infty)$，$\sigma=Eg^2/2\asymp m^{-2}$，$B_y=1$，无额外力偶。令
$$
  L=\log(2m),\qquad l=\log(2L),\qquad
  X=B_x+F,\quad Y=B_y+F,\quad F=\sum|f_i|,\quad M=m^2\max|f_i|.
$$
若
$$
                  M=o((mLl)^{-1/2}),                              \tag{1}
$$
则有与第一重极限相容的固定 $a,\delta>0$，使得
$$
 \boxed{\qquad
       X=O(m),\qquad
       \sum_{P}\sum_{\substack{e\in P,\ |\xi_e|\le a/2\\
                          ||w_e|-D|\le\delta}}
                  l_e b_e^2=o(1/m).
       \qquad}                                                    \tag{2}
$$
链取所有 $m$ 步左右贯穿链，$b_e$ 为实际单位步的竖分量，位置按中点。故 FullWall (1) 的 $\mathcal T=0$。作第二重极限时 $a,\delta$ 可在第七宽度的充分小固定邻域内共同选取，收敛速度不需要一致。实际未归一的得分平衡若 $B_y^{\rm orig}/\sqrt{mLl}\to\infty$，除以 $B_y^{\rm orig}$ 即满足 (1)。

**先处理未知的水平总力。** 将所有力再除以
$$
                     S=\max(1,X/m).
$$
下文直到最后一步临时用相同字母表示除后量，故 $X\le m,\ Y=O(1)$。不要求 $Y$ 有正下界。这样可直接证 (2) 第二项，最后用孔外估计恢复归一化。下文的 $o(1/m)$ 允许依赖给定的第一重极限。

## 2. 对接已知几何输入

这里只用如下输入，说明孔宽及能量范围的用法。

* [SeventhRadius §4](../bulk-jumps/proofs/SeventhRadius.md) 给该带的带权表面界、正缺陷系数、近边正法向导数、严格凸性和固定外框。按 [SeventhForce §3 第 5 项](../bulk-jumps/proofs/SeventhForce.md)，有界亏损下的局部孔边计数和最优者的内孔排除适用。因而 [ChainBlocks §§2–3](../bulk-jumps/proofs/ChainBlocks.md) 的外法线方块链、列和与内切圆比较适用，得到共同通道与端链界
$$
         |U_P|\le\sigma,\qquad |V_P|\le C H_*,
            \quad H_*=m^{-4/7}(dL)^{1/7},\quad d=O(1).
$$
这里 $U,V$ 是**未除以 $g$** 的物理位移，$d$ 为至少一的亏损参数。横坐标沿链为整数格位加 $[-\sigma,0]$ 的误差。横向总亏长为 $\sigma$，故始终可用同一种相位。局部柱和估计在 [RayLoss §3](../bulk-jumps/proofs/RayLoss.md) 同样用于此参数带。
* [ChainTransport §§3–5](../bulk-jumps/proofs/ChainTransport.md) 需要的加权误差积分是该文 (5)，由上述带权表面界直接得到。其余是按相邻链距离分组、有限个三角格小块的标号与局部排间比较。固定尺度因子可预先选足，随后选择下文的 $a,\delta$。只在孔边固定小管用正曲率，在外部用共同格标号。孔内排除使每条链都在上尖或下尖相应一侧，距该尖的高度至多允许 $O(1)$ 物理深度的越界。
* 体力费用用 $\sum_i\operatorname{dist}(X_i,\Lambda)\le C m$。此处用 [ReverseHeights §1](../bulk-jumps/proofs/ReverseHeights.md) 的证明：把外法线方块链上的近格误差积分，固定尺度 $s$ 的一个误差点至多计入 $C s^2$ 次，单次系数 $C/s$。加到其物理离孔距离的常数倍，用 ChainTransport (5)。孔边定厚管内点数 $O(m)$，直接用格覆盖半径。该步不用 ReverseHeights 后半的 $E\le1.31$ 或 $mg\le.51$。下文只在标号为实际最近格点时用此和界。
* 唯一需用孔边传力速率的是下面的起始截线估计。用 [StartingCuts (1)](../bulk-jumps/proofs/StartingCuts.md) 的**固定**横宽。其向两侧倾斜的小段、正曲率与法向角小于 $10^{-5}$ 的测力弧均在同一固定小孔的光滑边界上，先固定横宽再取网格极限。进入 [CollarStress (1)](../bulk-jumps/proofs/CollarStress.md) 的厚度为趋零的幂次，且有界亏损。六段测力弧取的正是 RayLoss (8) 证明中已核对的六个方向；在原水平切向用上、下两尖，不需旋转后对水平总力有局部一致界。GrowingFace 需要的全局切向上界这里已通过 $S$ 给出。此步骤不调用任何缩小横宽时的压力指数结论。

## 3. 一个固定孔尖框内的截力

取充分小固定 $a>0$ 和 $4\rho=\lambda a^2$，$\lambda>0$ 固定足够小。以顶尖为例，左、右 $|\xi|\ge a/2$ 且 $|w-D|\le 16\rho$ 的工作区离孔有固定余量。高度用当前孔，与极限高度的差最后可吸收到缓冲中。在 [GrowingFace (1)](../bulk-jumps/proofs/GrowingFace.md) 取 $h=4\rho$，侧区物理位移 $A=C/m$、例外参数 $B=1$、$\Lambda=O(1)$。起始项由 StartingCuts (1) 为 $O(M+m^{-4}Y)$，矩形体力为 $O(M)$。所以局部竖力与框内体力总模之和满足
$$
 Z:=\sup_{|w-D|\le4\rho}\lambda_m(w)\{|\xi|\le4a\}
              +\sum_{|\xi_i|\le 4a,\ |w_i-D|\le4\rho}|f_i|
        \le C(M+X/m^2+m^{-4}Y)=o((mLl)^{-1/2}).                   \tag{3}
$$
实际截线避开顶点。在同样有余量的侧区取固定宽度截断的过渡段 $a\le|\xi|\le 2a$ 及稍大缓冲。用 [ThinLayer (3)](ThinLayer.md) 的局部矩形版，沿横纵两向有限覆盖，工作块尺度为 $m$ 的充分小固定倍数，不必覆盖中心。得过渡段的水平格接触功
$$
              \mathcal H_0=\sum l_e b_e^2
                  \le C(Z/m+X/m^3)=o(1/m).                       \tag{4}
$$
在此处先用两侧实际竖力上界 (3)，不需要 $o(m)$ 排的条件。对任意部分水平接触，截断斜率 $O(1/m)$ 与 $|V|\le C/m$ 的交叉项至多 $C m^{-2}\sqrt{m X\mathcal H_0}=o(1/m)$，用竖截线积分及 Cauchy。

## 4. 只分一次组

按 [TipBalance §§2–3](../bulk-jumps/proofs/TipBalance.md)，把共同通道高度在 $|w_P-D|\le\rho$ 的全部链作为**一组**。令 $\psi$ 在 $|\xi|\le a$ 为一，$|\xi|\ge2a$ 为零，值在 $[0,1]$ 内，物理斜率 $O(1/m)$。用 $\psi V_P$ 测试各链竖平衡。左边为所需的 $\sum l_e\bar\psi b_e^2$ 加 (4) 的交叉项。右边为各相邻链端口之差 $G_\psi$，组首尾单口，及链上体力。体力按 §2 的物理位移和界，至多 $C M/m$。依 ChainTransport §§3–4 的分类求和。

1. 组首尾及丢弃层合计 $O(L)$ 个单口，每口至多 $C H_*Z$，其和 $o(1/m)$。按链所在排上下 $.4$ 物理距离处的横截线计端口，支撑有余量。
2. 对组内全部未丢弃坏层直接用 [SignedPorts (2)](../bulk-jumps/proofs/SignedPorts.md)。该文允许固定 $a<.01$，且 $mH_*^2=o(1)$。得
$$
 \sum_{\rm bad}G_\psi
 \le C\sqrt{Ll/m}\,(Z+H_*Y+M a\rho)
            +C(m^{-1}+m\sigma)Z+C H_* M a\rho=o(1/m).           \tag{5}
$$
这里 $Z$ 和 $M$ 与首项系数相乘正好由 (1)、(3) 给小量。$H_*\sqrt{Ll/m}=O(m^{-15/14}L^{9/14}\sqrt l)$。没有将带符号估计改成每口取绝对值。只取本组时，SignedPorts 的逐对上界非负，可按该文的同一总和界计算。
3. 对其余好层用 TipBalance §§4–5 的横移校正。列出所需量以核对单组和归一化。好层开部的实际最近格标号在支撑内齐全，彼此的排号不重叠。两侧各取外面固定小段的横移平均 $c_j^\pm$，$c_j=(c_j^+)_+-(c_j^-)_-$，端链另取零。自两条实墙用各长排的单侧符号、横步分离与 [BoundarySquares (1)](../bulk-jumps/proofs/BoundarySquares.md)，再用相邻长排及平均值变差控制短排，得 $\sum |c_j|\le C/m$。这些估计只需两侧固定孔外完整区域。用 $\psi(U-c_j,V)$ 测试开部。内部未截断格边主项为非负平方。体力至多 $C M/m$，端链水平误差至多 $C m\sigma Z$，校正的排间差及斜边截断费用均至多 $C Z/m$。由 TipBalance (10)–(11)，横步截断中含 $\bar U-\bar c$ 的不利部分至多 $C(Z/m+\mathcal H_0)$：若有缺步，按排横力差最多 $C Z$；若无缺步，横移非增，使用过渡段**本身**的接触平方和 (4)。含 $\bar V$ 的部分已在 (4) 后处理。故 $\sum_{\rm good}G_\psi=o(1/m)$。

合并即得加权链功 $o(1/m)$。底尖反射相同。选 $0<\delta<\rho/4$。由 [WallIntervals (3)](WallIntervals.md) 及共同通道高度，(2) 中所取边都已计入，且两端截断为一。固定 $a,\rho$ 只依赖极限孔附近的共同曲率和固定几何缓冲。

## 5. 恢复原力

选中链其余部分和未选中的链均在固定孔外区域。用 [LocalEnvelope (1)](../bulk-jumps/proofs/LocalEnvelope.md) 及实墙版本，取有限多个尺度与 $m$ 同阶的矩形。链在此区域为局部满接触排，一切链的功合计
$$
         \sum_P\sum_{e\in P} l_e b_e^2
                   \le C Y/m+C(X+Y)/m^3+o(1/m).
$$
代入 [IntegerPaths (1)](../bulk-jumps/proofs/IntegerPaths.md) 与 $2\sigma\sum r_P\le\sum l_e b_e^2$，得 $X/m\le C Y+o(1)$，因临时归一化下 $X\le m$。若原 $S\to\infty$，左侧为一而 $Y\to0$，矛盾。故 $S=O(1)$，恢复原力不影响 (2)。$\square$

在 [FullWall](FullWall.md) 中用此文时先得 $X=O(m)$，然后才用薄层极限。证明 (4) 调用的是 ThinLayer 的局部有限矩形不等式，独立于 FullWall 及本篇。条件 (1) 对所有正则高压层还没有得到。对不满足它的序列保留 $\mathcal T$，或另核 AllTips 的弱体力假设。

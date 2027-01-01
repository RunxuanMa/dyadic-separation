# 蜂窝力网与全整数跳数问题

**研究稿，2027 年 1 月 1 日。** 问题由 Runxuan Ma 提出和推动。这组推导、中文稿和核验程序由 OpenAI Codex 完成。未经过独立审稿或 Lean 核验。有限核验的范围见 [Checks.md](Checks.md)。

对单位正方形中 $n$ 个点，令 $F_n(t)$ 为最小间距至少为 $t$ 时的最大点对距离和，$J(n)$ 计可行区间内部向右的真跳跃。目的是区分突然损失和非常陡的连续损失。**这组工作没有增加已知真跳下界，$J(n)$ 是否沿全部整数趋于无穷仍然开放。**

**三排模型放回正方形**请读 [ChannelSquare](ChannelSquare.md)、[ChannelExit](ChannelExit.md) 和 [ChannelEnd](ChannelEnd.md)。前者用起始段得分比较限制平整区域的尺寸。后两篇处理短通道。在近墙区内闭合时，同一个位置必须有两条受力斜臂，但原模型的负横移又不允许把它们直接做成两条通到完整带的直链。需要继续检查换排接力和近墙区端点。副分支的三排模型以固定快照链接，九窗总量检验继续由副分支处理。

**本次更新处理了末端和换排。** 先读 [ChannelClose](ChannelClose.md) 和 [ChannelScale](ChannelScale.md)。在第一深窗起始得分条件及真实高压平衡下，中央近墙段若有正水平功，开口必在 $0<d<D$ 闭合，必须在同一点向两边传力。三排模型保留长度 $l$ 满足 $bGr^2l(1+rGl/\sqrt3)\le C D(D-d)$。当传力倍数 $b$、错配尺度 $G$、相对高度 $r$ 均有正下界时，$l=O(D^2)$。这里先固定孔再取大点数极限，最后比较不同孔。另有同一构型两翼的中央近墙总功上界，不预设具体模型。

[ChannelRelay](ChannelRelay.md) 说明频繁换排仍要在两条原斜线上各走至少 $D-d$ 的距离，且转走和留下的份额要共用同一批端排下降步。[ChannelBand](ChannelBand.md) 把必要条件换成上下两片真实完整带中的位移变化。[ChannelTotal](ChannelTotal.md) 给出不预先找闭合点的另一条推导。下一步要检验固定正孔下的短通道能否同时满足这些条件，尤其是两片完整带所需的变化能否和整排的得分最优性相容。副分支 [NineBudget](https://github.com/RunxuanMa/dyadic-separation/blob/d15b25a87933402c1af0de6684769538c19645cd/papers/bulk-jumps/proofs/NineBudget.md) 已指出，消去靠墙区横功后还需控制完整排。

**与副分支整链回落的对接**见 [ChannelReturn](ChannelReturn.md)。同一窗口中，能产生高度回落的路径与中央短通道的闭合点占用不同的竖力。把两个斜率放在一起检查后，靠孔部分在每个高度最多读四个中央位置。较远的路径则受同一份整翼横移积分约束。第 5 节将这两个限制代回副分支的双折检验。

**第一深窗的接续工作**请先读[九个窗口的反向检验](WallSpread-handoff.md)。它检验即使消去靠墙区域的横功，剩余区域是否仍能承担全部连续下降。若这一步确实影响总量，再复核 [WallSpread](WallSpread.md) 的条件和证明。

## 最值得先读的三件事

1. 原来对两个斜向一起算，还要为横向传力额外留一笔费用。现在用 [SameSide](SameSide.md) 的切表方法，可以原地保留所有水平臂。重接半径不随拆分的力份数增加。副分支已用另一种办法得到同一个总量不增结论。[Choice](Choice.md) 进一步说明，若两对斜臂各自的四股力相等，右水平臂至少同样大，两个出口的超出量合计至多为入口的一半。一般情形会有两份合成一份，见 [DoubleTurn](DoubleTurn.md)。
2. **单独可读的有限结果**见 [WallIntervals](WallIntervals.md)。在短短一段墙上扣除恰走 $m$ 步的贯穿链后，剩余横力由该段附近的竖力控制。无需先有总横力上界。单个墙点的剩余力可达 $\sqrt m$ 量级，整段的极限密度常数为 $1/2$。两者都给出无体力、距离精确、逐点平衡的例子。还有一个直接的力矩公式，给出同一张网左右墙按高度加权后的差值界。例子不要求全局得分最优。
3. **最接近跳数问题的结果**在 [ExitMark](ExitMark.md)。第七宽度附近，在预先固定 $mg$ 参数带且体力相对上墙力足够小时，原先对远离孔尖的那段侧墙得到的力比上界 $2$ 可以延至整面侧墙。请优先审读该文 §§3–5 的出发截面替换及 [FixedTips](FixedTips.md) 的单尺度证明。这条论证使用“第七宽度”的得分形状，和一般六臂重接可以分别核阅。

## 小结与条件

全部接触功按副分支 LinePower 的 $g/2$ 约定。取 $B_y=1$，体力已同比归一化。$G=\lim mg$ 是每个第一重序列的固定正数。当再次令 $R\to R_7$ 时，是否要求这些 $G$ 具有共同上界很重要。

| 情形 | 结果 | 主要条件 |
|---|---|---|
| 任意同侧重接 | 可消去 $\Psi_H$ | 同一内点、同一平衡、同一法向侧，允许入口转轴 |
| 第一深窗的一翼 | 有功的斜线须有一段相同竖力名次走满全程 | [GateRanks](GateRanks.md) 的条件 (C)，不自动假定 |
| 第七宽度附近的开带 | 两翼三向功至多为 $C\mathcal E$，趋向精确宽度时消失 | StableRoof 的起始得分条件及真实高压平衡，无需 (C)，$C$ 不依赖 $G$ |
| 两个过渡高度 | $o(m)$ 排中的功只能向四个交点、两个孔尖集中 | 公共格孔外功，$X=o(m^2)$，允许第二重 $G$ 无界 |
| 孔尖 | 最短贯穿链在这里的归一功消失 | $M=o((m\log m\log\log m)^{-1/2})$，并非全部近孔边 |
| 整面墙 | $1\le\liminf Eg B_x\le\limsup Eg B_x\le2$ | $R=R_7$ 或第二重 $G\mathcal E\to0$（含 $G$ 有界），$M=o(m^{-2/3})$，同一真实平衡及 [ExitMark §1](ExitMark.md) 的其他输入 |

这里 $X=B_x+F$，$F$ 是外加体力总模，$M=m^2\max_i|f_i|$。$E$ 为副分支能量参数，$\mathcal E$ 是 StableRoof 的位移误差。四个交点位于两条水平过渡截线与斜切线的交会位置，在孔边之外。另两个孔尖在孔边。孔边上还有四个斜切点，三组位置不能混用。

## 与副分支对接

本文用 [RunxuanMa/dyadic-separation 的副分支](https://github.com/RunxuanMa/dyadic-separation/tree/research/bulk-jumps/papers/bulk-jumps) 为背景。可按 [a8ad4ed 的快照](https://github.com/RunxuanMa/dyadic-separation/tree/a8ad4ed650ae71ba64aa59aa235425a073e4ce00/papers/bulk-jumps) 定位本文相对链接，后续同名文件以其实际内容为准。

* 副分支的 [HornShift](../bulk-jumps/proofs/HornShift.md) 和 [SameSideFlux](../bulk-jumps/proofs/SameSideFlux.md) 已经解决原始同侧总量问题。本目录的 [SameSide](SameSide.md) 提供范围受控的直接构造，另由 [BlockSpectrum](BlockSpectrum.md) 接到 [Choice](Choice.md)。不把原结论重复计作两项发现。
* [ForceFlux](ForceFlux.md)、[WallInflow](WallInflow.md)、[GateAtoms](GateAtoms.md) 到 [WingPower](WingPower.md) 给出按三种实际功计费的办法。[GateArms](GateArms.md) 单独建立横向投影界与入口力的分解。
* 在副分支 [WingAtoms](../bulk-jumps/proofs/WingAtoms.md) 的相应入口费用为零时，用 [ThroughLines](ThroughLines.md)、[ConeTrace](ConeTrace.md)、[MovingRank](MovingRank.md) 和 [GateRanks](GateRanks.md) 继续追踪斜线。副分支的 [WingSorting](../bulk-jumps/proofs/WingSorting.md) 与 [DropTransport](../bulk-jumps/proofs/DropTransport.md) 使用整理后的比较网。这里按真实竖力累计的名次和比较网中的横移增量是两种量，不能互换。
* 副分支 [CenterWave](../bulk-jumps/proofs/CenterWave.md) 定理 1 给出了第一深窗靠墙区域中线上下两侧的位移。两侧水平位移相同，且水平位移为正处没有竖向裂开。这里要估计的是一整段墙上的力。位移相同仍允许沿中线的水平方向发生变化，不能直接消去这项功。
* 在靠墙的中心线初段，副分支 [WallSaturation](../bulk-jumps/proofs/WallSaturation.md) 从墙端集中竖力推出没有真实横功。新稿 [WallSpread](WallSpread.md) 用逐渐加长的排表，扩大到没有墙端原子但靠墙累积竖力满足该文 (1) 的情形。§7 进一步给出必要条件。若竖力一直分布到墙边而这段仍有水平功，则至少要有单个靠墙点承担不趋零的水平反力，许多微小反力相加不够。请着重复核其 §§2–4 和 §7 的极限传递。该文并未宣称任意近墙分布都符合条件。
* 对第七宽度，更短的路线是 [SeventhCore](SeventhCore.md) 到 [ThinLayer](ThinLayer.md)、[FrontLoad](FrontLoad.md)、[FrontBudget](FrontBudget.md)，再合并 [WallIntervals](WallIntervals.md)、[FullWall](FullWall.md)、[FixedTips](FixedTips.md) 和 [ExitMark](ExitMark.md)。其中整面墙的论证没有依赖 (C) 或逐条斜线的名次传播。[NarrowFront](NarrowFront.md) 允许第二重的 $G$ 增长，只要 $G\mathcal E\to0$。

## 第七宽度的独立复核

先复核 [ExitMark §5](ExitMark.md) 在真实薄层出口把转向段提前的代价，以及 SignedPorts 对固定孔尖框内全部坏层的求和。随后考虑把 $M=o(m^{-2/3})$ 降到无跳正则层能保证的强度，并查清能否直接控制 $G\mathcal E$ 或去掉乘积条件，使得可以在选择 $mg$ 上界前确定邻域。即使这两点都完成，仍要排除很多窗各自以 $EgB_x/B_y$ 落在一到二之间的方式连续下降。九个窗口共享点数和算术关系，但来自不同间距的最优者不共享一张力网。

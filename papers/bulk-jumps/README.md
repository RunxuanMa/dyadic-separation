# 固定中央孔、连续下折与真跳分离

本目录为独立研究分支 `research/bulk-jumps`，几何输入以 `bbeec0a` 为基线。以下是研究证明稿，可按链接逐步审查。没有把局部极值、极限不连续或候选构型计作有限点数的全局真跳。

[给主线的交叉核对说明](ForMain.md)列出了整网可直接使用的部分，以及固定正孔和负错配的适用边界。

## 最主要的结果

记 $F_n(t)$ 是单位正方形中最小间距至少为 $t$ 的 $n$ 点最大无序欧氏距离和。$J(n)$ 数内部真跳，$K(n)$ 数连续向下折点，$V(n)$ 只数其中右导数为 $-\infty$ 的点。详见[结果与量词](Results.md)。

* [平方根折点](proofs/RootTurns.md)给出 $V(n)\to\infty$，故 $K(n)\to\infty$，沿全部整数成立。每个给定的固定正整数 $r$ 和每个充分大的 $n$，都可在指定的接近饱和但有固定正孔的密度带内找到 $r$ 个不同的 $t=1/m$。各点的平方根损失系数为 $\Theta_r(n^2)$。
* [连续损失](proofs/ContinuousTurns.md)给出这些点各自都有宽度 $\asymp_r n^{-2}$ 的无跳窗口，窗口中的实际下降为 $\asymp_r n$。[逐点压力下界](proofs/ForcedStrip.md)与[统一开启](proofs/UniformOpening.md)还给出右侧每个子尺度上的双边估计 $F_n(1/m)-F_n(1/m+h)\asymp n^2\sqrt h$。若先固定 $m^2-3q^2=1$ 的网格，窗口可同时覆盖整带 $\Theta(m^2)$ 个点数，累计纯连续损失 $\asymp m^4$。
* [统一急降](proofs/UniformWindows.md)与[排高表临界值](proofs/TableThreshold.md)研究更深的另一个窗口。在适当的固定带上，单个点数的实际下降至少为 $(1-o(1))n m^{1-\epsilon}$，覆盖整带整数。这里 $1.2913021019141568998<E_*\le1.2958203125$。尚未分离该窗口的连续份额。当前没有由本目录证明的 $A(X)$ 新下界。
* [一阶经验测度](proofs/BoundaryDerivative.md)与[跨点数交换](proofs/Marginal.md)证明，在同一固定正孔带、有界亏损的条件下，点数改变量 $u$ 趋于无穷且 $|u|=O(\sqrt n)$ 时，扣除体项和表面项的增量是 $o(\sqrt n |u|)$。可将单次足够大的真跳传给同一间距附近一整段整数。该推论需要一个起始真跳。

## 相邻点数与负错配

[精确四峰传递](proofs/ExactFour.md) 给出参数 23 在 $t_4$ 的有限补全。单空位匹配类里，得分比右迹高出任意固定正数倍 $1/k$ 的构型都能原地补回一点，恰有六条新接触。闭最优值精确等于最佳直接删点所得。闭值和右迹的跳幅首项完全保留，$k$ 倍跳幅趋于 $.2109150325\ldots$，与主线 [TwoLimits 定理 2](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/papers/paths/TwoLimits.md) 的原点数常数相同。全局推广仍以全平面单缺口性质为充分条件。原点数的闭最优者最终全部是四个整峰，后一句无须该条件。

[四峰传递](proofs/FourTransfer.md) 在参数 23 的四原子真跳 $t_4$ 上给出相反方向的严格比较。从 $n$ 点四峰构型直接删掉方心最近点后，比全部严格增距的单空位匹配者都高 $.18/k$ 以上。在原点数上无条件地改进主线的全局跳幅下界至 $.189/k$。若全平面单缺口性质成立，少一点后的全局跳幅也大于 $.18/k$。证明分为[常数项及缺口抵消](proofs/FifteenWindows.md)、[任意小增距](proofs/FourTangent.md)和[有限得分比较](proofs/FourTransfer.md)三步。

[相位距离与右开运动](proofs/OpeningBall.md) 给出负错配下阻止同一真跳传给相邻点数的判据。参数 11 的原点数跳幅大于 $.12$。少一个点时，所有单空位匹配类最优者在 $\mu_2\pm1/2$ 窗口内都能沿真实线段严格增距，匹配类最高分一致 Lipschitz。若无穷多项在该窗口仍有任何大小的**全局**真跳，就给出全平面单缺口性质的反例。全局无跳目前仍有此条件。

[单空位常数项](proofs/Eleven.md) 给出更细的得分比较，右迹超过任意直接删点得分 $.00037$ 以上。证明用到了[方心权差](proofs/CenterWeight.md)。

[负错配删点](proofs/SignedVacancy.md)给出参数 23 的双原子一级及 26、44 三个主线真跳处的严格障碍。从原点数的任一闭可行者删去 $1\le p\le c k$ 点，新得分都低于 $n-p$ 点严格右迹，且差有固定正下界。后两条的原点数得分使用主线提交 a098b0e。新点数是否在同一处仍有真跳，须进一步比较不可补全的缺陷。

[逐点交换](proofs/ShrinkingExchange.md)对有较多缺位的趋零孔给出另一种方法。[跳幅传递](proofs/ShrinkingTransfer.md)说明在有界亏损和足够大的起始跳幅下，可同一间距跨点数传递。两种错配符号皆可用。[人口二次项](proofs/VacancyProfile.md)计算正错配下跨越体容量的得分修正。

[平面单缺口的角度加权](proofs/VacancyAngles.md) 证明平方可和重排的非平凡反例必须有一点离最近格点超过 $3/8$ 个格距。[原单位边的限制](proofs/ShortBonds.md) 还表明，在原相位的任何最近格点指派都必须有重复标号，或有一对相邻标号的距离超过 $\sqrt3$。全平面问题仍未完全解决。

[平移相位定理](proofs/GenericPhase.md) 则对任何单缺口重排都给出无重号的最近格点编号，允许在编号前整体平移格子。重号点对数的相位平均严格小于一，因而有非空开集可以使用。逐面插值得到全平面保向同胚。

[移动未用标号](proofs/MoveHole.md) 消去了相位变化所带来的位移限制。只要有一个无平局、无重号的相位使每条原单位边的新长度都不超过 $\sqrt3$，重排便平凡。因此参数 11 的删点后无跳或参数 23 的四原子级删点后保跳若在无穷子列失败，相应平面反例在每个无平局、无重号相位都必须有相邻标号的距离严格大于 $\sqrt3$。

[六条径向射线](proofs/RadialBudget.md) 进一步给出定量的必要条件。在每个这样的相位，按不计重的原单位边求和，必有 $\sum_e(l_e-\sqrt3)^+>.04186$。这里 $l_e$ 是变形后的长度。

[六点环的两条路径](proofs/TwoArms.md) 用代价不增的重编号把下界提高到 $5/58=.08620689\ldots$，同时给出不依赖相位选择的点对必要条件 (11)。

[相位面积与单边超长](proofs/PhaseGap.md) 给出无重号且无平局的相位占比 $>.08$。若非平凡反例存在，占全部相位 $>.034$ 的一组可用相位中，每个相位至少有一条原单位边的实际长度超过 $\sqrt3+10^{-6}$。长边不必属于 Delaunay 剖分，排除这种情形仍是开放问题。

## 整段缺位点数的可行端点

[表的自嵌递推和定价](proofs/TableRecursion.md)给出上面的新常数。[VacancyWindow](proofs/VacancyWindow.md) 把同一 $E_*$ 用在真正的可行端点。对任意固定 $0<\epsilon<1$，$0<g=m-\alpha k\le m^{-\epsilon}$，$N=\lceil(2m+1)(k+1)/2\rceil$，有
$$
 \frac{2(m-1/T_n)}{g^2}=E_*+o(1)\qquad
                      (N-m^{1-\epsilon}\le n\le N).
$$
[完整匹配的另一证明](proofs/FullEndpoint.md) 在 $mg\asymp1,n=N$ 给出单侧余项。端点不计入内部真跳。

## 边中点附近的另一条路线

* [四角放大](proofs/CornerConvexity.md)证实边中点相接以前，除临界处缩小的误差带以外，有限点数的最优值一致强凸。由[连续形状导数](proofs/MidpointResponse.md)和[斜率分解](proofs/UpwardSwitches.md)，在临界值左侧一段固定区间，每个充分大的点数都有 $\gg\sqrt n/\log n$ 个不同的全局向上换支间距。它们不计入 $K$ 或 $J$。
* [中线过流与真跳](proofs/NeckBudget.md)给出两者相加的累计公式。在刚连通、对数宽度 $\delta\to0$ 且 $n^{1/4}\delta\to\infty$ 的窗口，归一后两者之和等于显式正常数乘 $\delta^3(1+o(1))$。单次真跳至多为 $O(n^{3/2}\delta^2)$。这里仍允许完全由连续过流承担。

## 证明顺序

1. [自由边指定相位的拼接](proofs/RegisteredEdge.md)、[外部逐点位移界](proofs/NoBubbles.md)和[固定空洞带比较](proofs/BulkComparison.md)给出整数压缩开始时、所有实际全局最优者的外部位移极限。分组缺数论证见[有界错配时的得分第 4 节](proofs/BoundedScore.md)。
2. [穿过孔的截段功估计](proofs/SlitWork.md)排除带竖向反力的自应力。[连续下折](proofs/ContinuousTurns.md)将平均下降与无跳结论相连。
3. [精确贴墙带](proofs/PinnedStrip.md)将底、顶附近的小位移压为严格零。[平方根折点](proofs/RootTurns.md)辨认所有强制接触，定位下折并给出系数双边界。
4. [带压缩量的墙带递推](proofs/ForcedStrip.md)给出下界。[近接触功](proofs/NearWork.md)允许尚未接触的点对与不等高的力偶。[斜截线与间隙费用](proofs/UniformOpening.md)给出任意小尺度下的实际构造。

跨点数的另一条证明从[自由边平均点数修正](proofs/FreeMass.md)开始。将格相位同时带入自由边的局部极限，沿任意格向量平移内层后再接合，可确定改点数的极限代价及经验势的一阶项。这条论证不需要先证明折点。

## 其他研究路线可复用的部分

| 输入 | 可使用的结论 |
| --- | --- |
| 任意方形内的实际单位接触平衡 | [整数步数与压力](proofs/IntegerPaths.md)把压力分成最短跨墙链和由竖力控制的余项，允许等高力偶 |
| 完整的微扰三角网，或可以补回这样的整网 | [竖向归一化](proofs/VerticalWork.md)给正负压缩两侧的力比限制 |
| $m>\alpha k$，$m(m-\alpha k)$ 保持在正紧区间，取较大奇偶类的全部标号数 | [整网推论](proofs/FullTransfer.md)排除 $1/m$ 及其左侧小区间的真跳，并给 $1/m$ 的精确折点类型 |
| 孔面积趋零，$mg$ 保持在正紧区间 | [有界错配时的得分](proofs/BoundedScore.md)给前沿得分的常数级比较 |

后三项都不能无条件移至另一符号的错配。特别地，固定正孔结论未经补证不能用于孔面积趋零时的应力集中。

[仍未解决的问题](Open.md)与[计算证书](certificates/README.md)分开保存。解析证明并未由证明助手端到端验证。

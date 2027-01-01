# 结果与量词

以下为本分支研究结论。涉及计算证明的部分单列证书，实际最优构型的定位依赖仓库原有几何估计。没有假定结论适用于尚未证明的点数范围。

## 完整长排的速度门槛

[LongObservations (1)–(4)](proofs/LongObservations.md) 用孔边原有的短段作为观测，消掉短底排的交替运动。[FastLong](proofs/FastLong.md) 给第二份估计，孔外只用斜步、墙及任意小批以外的长排横步。完整长排的横步与两竖墙隙的间隙总量合计 $O_\gamma(1/m)$，故在 (5) 中可只保留 $s'_e/s_e>c_\gamma mZ$ 的这些行。若其他项不足，须有相应关闭量或频繁换段。常数及孔层短弦上界允许依赖余量。运行 [long_observations.py](certificates/long_observations.py)。

## 去掉最贵的一批短排

[TrimRows 定理 4 及推论 5](proofs/TrimRows.md) 在 NoLongCost 的孔外余量 $\gamma$ 和匹配精度之后定 $\rho_\gamma>0$，允许再按任意准则去掉 $\lfloor\rho_\gamma m\rfloor$ 条短排的外部横向开隙。做法是在每个被删短排的两端沿斜线改变系数，镜面反射后再截断。若其他费用不足，快速层上至少 $\rho_\gamma m/2$ 条不同的短排各有当前加权费用 $O_\gamma(1)$，且各自的加权快速开隙至少 $c Z$。运行 [trim_rows.py](certificates/trim_rows.py)。

## 不计长排横向开隙

[ShortObservations (1)](proofs/ShortObservations.md) 用两族斜线读数、短排横边和三面墙标记控制逐排速度模和与全部平方和的平方根，包含短底排。[ShortExterior (4)](proofs/ShortExterior.md) 平均相邻两排的一阶矩，墙角按实际相位截断。[NoLongCost (1)–(2)、(6)](proofs/NoLongCost.md) 在两类窗口各自起始段、任意充分小固定余量以外，计费行中同时删去长排横边，保持当前间隙界和与余量无关的连续损失估计系数。首段长度在余量之后选。整数检验见 [short_observations.py](certificates/short_observations.py)。

## 增长亏损下的稀疏计费

[AdaptiveBand (4)–(7)](proofs/AdaptiveBand.md) 按实际缺陷密度调节孔边带宽。[CellWork (1)–(2)](proofs/CellWork.md) 在截墙胞元上施加非负压力，消去交错墙的半格宽度。[SparseOpenings (1)–(2)](proofs/SparseOpenings.md) 用同一组行控制正开隙并使其当前加权间隙和至多 $Cmd$。固定正孔紧带、全局最优、$d=o(m^2)$ 即可。补入行后的双边有界平衡不是活跃约束平衡。

[LogOpenings](proofs/LogOpenings.md) 将两种孔带的多窗口分别检验到增长得分层。在每个充分大的整数、任意预定固定组数上，每个无跳窗除对数测度 $O(n^{-(\xi-\nu)/2})$ 外的全部层，都要有一组预算内未接触行以超过 $m^\nu$ 的相对速率承担正量张开。无跳时九窗对数积分的必要量为 $\Omega(\log n)$。单调扩大也可以通过该数量级检验，尚需排除真实接触网中的这种行为。

## 单侧长度变化与补入行的平衡

[AnnularPairs](proofs/AnnularPairs.md) 用朝外的短弦处理全部孔边站点，允许任意缺陷。[WallCalibration](proofs/WallCalibration.md) 给四墙正权及带墙的刚体拟合。[OpeningRates (1)](proofs/OpeningRates.md) 只用正在增加的长度，控制全部速度模的和、局部长度的双向变化及墙法向速度。在两种窗口各自的最初一段，(5)–(6) 对真实连续损失成立。孔边带宽度可任意预定，短弦上界和估计系数与之无关，首段长度在孔带宽度之后选。不能省略未接触的阻挡点对或把补力当作原压力。

[FillStress (1)、(4)](proofs/FillStress.md) 在补入的每条点对行及墙标记上给同阶的上下界，允许每点得分力有一小份独立扰动，并给跨构型的有限比较。原接触行外部的开隙项不能直接望远镜相消。

## 只计水平越界速度和阻挡图上的开隙

[ProbeFlow](proofs/ProbeFlow.md) 对每个闭值全局最优者和每个竖移步长给出一份有界路径流。沿真实正则运动，[ProbeWork (5)–(6)](proofs/ProbeWork.md) 将全部连续下降限制在水平速度越出两墙速度区间、未接触的阻挡点对及未贴墙的墙隙打开这几项。取步长至少 $m^{-a}$ 时，每组九窗误差 $O(\sum_j h_j m_j^{2a})$，不计下折次数。辅助流与真实平衡的作用不同。


## 先选孔带的全墙估计及其反向检验

[SeventhLines](proofs/SeventhLines.md) 先用全局得分比较排除单条斜线的损耗，[MarkedTrace](proofs/MarkedTrace.md) 在一条路径上只对选中的横步合并计费。[WholeWall](proofs/WholeWall.md) 证明在第七宽度右侧，任给误差先固定孔带，再固定任意 $0<c_0\le mg\le C_0$，可取统一起始段使 $EgB_x/B_y$ 在 $1$ 与 $4(1+c)$ 之间至给定误差，$c=(\sqrt{2E_7-1}-1)/2$，条件是 $B_y\ge m^{.111}$。任意固定 $\nu_1>1/2$ 的门槛 $m^{\nu_1}$ 或自应力时上界降至二。若另有 $G(R-R_7)\to0$，相应上界再减半。

[TwoSidedNorm (1)](proofs/TwoSidedNorm.md) 在真实九窗首段上的任意可测正则层给反力积分双边界，低压余量为 $O(n^{-(\xi-\nu)/2})$。起跳自应力也满足相应估计，见该文 (3)。此项未推出真跳。

## 截断传力与全部竖墙上的水平反力

[LocalSlant](proofs/LocalSlant.md) 给斜增高所需的区间下确界，[ClippedTurns](proofs/ClippedTurns.md) 和 [TurnBudget](proofs/TurnBudget.md) 用实际力流的转向次数和 [LinearSlits](proofs/LinearSlits.md) 的列缝余量估计总和。[SeventhTurns](proofs/SeventhTurns.md) 在 $R=R_7+\delta,\ \delta\ge0$ 给 $O(\sqrt{G\delta}+G\delta+\delta)$。[PhaseTargets](proofs/PhaseTargets.md) 能在自然密度一上选任意多窗使 $G\delta$ 小，也给出全整数障碍。[SeventhTips](proofs/SeventhTips.md) 把这一选取接到真实高压层。该选取不产生同范数九窗。

[WallRemainder](proofs/WallRemainder.md) 给任意接触网的墙段界和空弦阻断。[RoofTrace](proofs/RoofTrace.md) 在 $R=R_7$ 把孔尖高度的最短链横功合到一个竖力路径首尾差上。[TipEntry](proofs/TipEntry.md) 在此极限将全部墙力而不只远侧墙力限制到两侧断排的切线入射。$B_y=1,\ M=O(m^{-.111})$ 时 $1-o(1)\le Eg B_x\le 2(1+c)+o(1)$，在固定 $\nu>1/2,\ M=O(m^{-\nu})$ 时趋一。后一条件尚未覆盖全部正则高压层。

## 比较网中的移动界线和受力路径

[FrontTiles](proofs/FrontTiles.md) 用一张网的同一时刻同时选取速度接近一的界线，速度较大的界线用另一张固定网上的共同表。[FrontReplay](proofs/FrontReplay.md) 将这些步放回实际排。[NoSlowPlateau](proofs/NoSlowPlateau.md) 证明在任意连续开区内的单侧最小值等式，进而 [HeightTangents](proofs/HeightTangents.md) 对所有连续放大极限也得到相同等式，特别给出 $\partial_t^a v=|\partial_x^a v|$ 几乎处处。假设是 DelayedWaves (1)，包含略退能量上的得分控制。不是原间距连续开动。

[ZigzagRise](proofs/ZigzagRise.md) 以实际单位接触实现斜功和连续爬升的低台，只在两截口指定竖力。[ZigzagSwap](proofs/ZigzagSwap.md) 不改间距即排除其端排固定的版本。上项排除了仅一块开矩形有这种低台的最优极限。

[SlowTrace](proofs/SlowTrace.md) 对两个孔带把斜增高限制为慢于晶向的受力路径上读出的绝对连续增量。[HalfRays](proofs/HalfRays.md) 合并 [SlitTimes](proofs/SlitTimes.md)、[NullLevels](proofs/NullLevels.md) 的第七宽度精确极限，在 $R=R_7$ 的第一重序列及规定反力条件下得到 $EgB_{\rm far}/B_y\to1$，不能直接移到第二重极限或第一深窗。

## 第一深窗的完整排与斜切点

[HalfReaction](proofs/HalfReaction.md) 将下述两口无正量回落的反力条件推进至任意固定 $\nu>1/2$。[RankColumns](proofs/RankColumns.md)、[MeanHeights](proofs/MeanHeights.md) 与 [MeanFlow](proofs/MeanFlow.md) 给出的夹层估计允许接触链换排，并按同一层的真实水平力平均。没有把不同窗口的力放在一起平均。干净厚层的横向侧费由 [TwoAnchorTrace](proofs/TwoAnchorTrace.md) 支付。


取起始相对亏损趋零的第一深窗序列，$mg\to G\in(0,\infty)$、固定正小孔。两口 $d_\pm>R$。任意固定 $\nu>14/25$、$c>0$，在原上墙力 $B_y^{\rm orig}\ge c m^\nu$ 的实际得分平衡或无体力归一自应力上，$D_{\rm mid}=o(1)$。证明依次改用 [TurningPorts](proofs/TurningPorts.md) 的同排水平功、[GradedSections](proofs/GradedSections.md) 的中段分档、[SlopeProjection](proofs/SlopeProjection.md) 的辅助链逐次正交、[ProjectedSections](proofs/ProjectedSections.md) 的分层、[RankShiftProjection](proofs/RankShiftProjection.md) 的换排费用及 [SmoothProjection](proofs/SmoothProjection.md) 的卷积内积，最终合计见 [SmoothedSections](proofs/SmoothedSections.md)。

[Accordion](proofs/Accordion.md) 给出真实三脚接触的有限矩形自应力（相应边界有支承），允许短步累积出整排投影亏损。满足 [AccordionSwap](proofs/AccordionSwap.md) 的四相邻同相长排在同一间距有严格增分的有限替换，因而全局最优者不能含这种块。局部版本须另有侧边余量。


[InnerSections](proofs/InnerSections.md) 将下文无回落的反力条件降至任意固定 $\nu>3/5,\ B_y^{\rm orig}\ge c m^\nu$，所用两长排口仍须 $d_\pm>R$。[RowSlices](proofs/RowSlices.md) 独立于这个加强的反力条件。$S\ge .574$ 时，所有振幅趋零的整链合计功至多 $.018+o(1)$，排除了薄高度带逐个接力的反例模型。若还满足无回落、整链饱和，则双大步类和宽 $.02$ 的近常排保留部分合起来仍缺至少 $.080$，其中近常排可略去千分之一的格位。

以下使用 [AllWings (1)](proofs/AllWings.md)，固定小正孔，$mg\to G\in(0,\infty)$，不要求 $G\le.51$。对 [NineBudget](proofs/NineBudget.md) 中的起始相对损失 $o(1)$ 可用。格号取任一晶向，位移 $W$ 除以 $g$。在中央开带孔外任意内紧段上，若势梯度沿线法向分量几乎处处非零，则一个实际格号上 $g\sum|\Delta W|^2=o(1)$，包括非接触格步。斜线全满足此条件。水平线只剩中央线例外。见 [RankSplice](proofs/RankSplice.md)、[NoStraight 定理 1、推论 3](proofs/NoStraight.md)。

闭值最优者的非负平衡除以上墙力后取体力趋零。两长排口 $w=\mp d+o(1),\ R<d<T$ 之间，正回落只能经中央截力原子 $\pm R$。每份回落在一个指定斜切点支付二次弯曲，见 [TangentDrop (4)](proofs/TangentDrop.md)。在 $m^2\max|f_i|=O(m^{-\nu}),\nu>1/2$ 时，付费路径必须进物理法向宽度 $O(m^{2/3})$，见 [OuterTangent](proofs/OuterTangent.md)。若 $m^2\max|f_i|=o(m^{-2/3})$，则对任意固定 $R<d_\pm<T$ 两口间回落积分 $o(1)$。包括零体力，也包括原上墙反力 $B_y/m^{2/3}\to\infty$。此时等长双折齐备的整链功至多 $.8051+o(1)$；[CutBalance](proofs/CutBalance.md) 可只留整链功未饱和及高度分散两项。统一首段、常数与选网量词见 [NoReturn §3](proofs/NoReturn.md)。

## 三窗的同间距移植

[OrderedMarks](proofs/OrderedMarks.md) 构造同一子列上的有序累计曲线。由 [TailMotion (1)](proofs/TailMotion.md)，从某一物理侧起取受力名次的有号超出量最大值，只有取尽荷载且另一侧的斜号反向时才可有连续正增量。尤其任何内部截断的主项及全部奇异连续正项都能消去。[TailFlux (1)–(6)](proofs/TailFlux.md) 对两种上行方向在同一真实平衡中合计，消去三轴交叉点的全部正原子。若条带没有两端及侧边的异常输入，必须有先正后负的来源和充分大的累计系数才能有两轴功。没有小错配限制的部分是局部估计。尚未为实际正方形建立无输入或排除全取。


[RankTails (2)](proofs/RankTails.md) 对任意六臂去掉右臂费用，同时上移的选择限于两种上行出口各自从右起的一个末段。两下口在 (5) 的任一分配都能支付。小于六种臂力的同一份数上，上端所有分法的最大值不超过下端所有分法的最小值。量是按受力位置累计的有号差，允许正负抵消。


[同侧比较](proofs/OpenSide.md) 允许任一侧水平外臂有力。另一侧为空时两条斜向的正超出量之和在此侧不增加，左上口还可按入排名次配对。若两侧都有力，得到以端力乘右侧宏观上界与标记的差为费用的估计。[精确三叉](proofs/SplitTurn.md) 实现了单轴式里的全部费用，排除只从同一种入口支付的加强。这个无限三角格上的例子只验证分离和非负平衡。

[OuterTracks 定理 1](proofs/OuterTracks.md) 在一般三向力网上保留横臂，按各层左右名次重写水平力。任意选出的右上、左上出口可以同时向各自外侧远移，除相应名次及在重排中跨越入口方向分界的未选名次外，不改其余入口。[OuterTransfer (1)–(2)](proofs/OuterTransfer.md) 在任意内点，包括三轴都有原子力时，证明两个外侧超出量各自只能由对应入口段支付。分段按左上出口总力切开，两个入口段不交。若两条入口的受力标记均不超过各自两侧的较小值，则两条上行臂都不可能产生外侧正超出量。

[ArmExtension (1)](proofs/ArmExtension.md) 在内点六臂放大的中间尺度上把口处压力沿直排继续送到任意固定倍的更远距离，真实投影的荷载加权绝对误差趋零，允许原接触中断。[TwoAxis (1)–(4)](proofs/TwoAxis.md) 对一对相反臂均为零的任意内点，给每个轴的进出口标记分布一个耦合，出口减入口不超过该轴两侧宏观投影增量的较小值。这样的交叉点一概无需正增长费用，允许两轴都有任意大的原子力。内段上若两端无异常输入、也无三轴同时有力的点，则无接触功。$G$ 无小常数限制。

[TrackSwitch (1)、(6)](proofs/TrackSwitch.md) 将两种外臂轴向的有限非负平衡转为两张交错表。任一轴同分位的一组进出口可同时向任一侧远移，别的口保留。对同一个有小分离误差的格场比较新旧网的功，所有正差之和只付一次总误差。结论涉及荷载分位，不断言原有路径一一对应。


[SideChords (1)–(3)](proofs/SideChords.md) 在原表外加一条更长的平弦，以斜号重排处理任一非减阈值 $C\in[\min U^\pm,\max U^\pm]$，正负量在非原子部分沿各自方向传播，阈值处功为零。原子仍用同一总预算。[AxisFlux (1)–(3)](proofs/AxisFlux.md) 证明内区宏观功满足 $\mathcal M^\theta=\mathcal P-\sum D_L K_C$，阈值为对应平滑核给出的两迹加权平均。任意内紧块上总变差绝对可和，全部功都由承载正质量的可数条晶向直线读出。


[StarShift (2)–(4)](proofs/StarShift.md) 沿一轴保留全部受力标记，用两侧常规值控制另两轴一阶矩之和。[StarBudget (2)–(3)](proofs/StarBudget.md) 以两端各可独立截断的测试同时控制正部和负部。若 $X$ 是真实投影高于两侧迹的部分乘轴力，$Y$ 是低于两侧迹的部分乘轴力，按该文归一化，则在任意内紧块 $A$ 有 $\sum_{P,e}((X_R-X_L)_++(Y_L-Y_R)_+)\le 2\mathcal M_{\rm atom}(A)$，还保留新臂的附加项。$\mathcal M$ 是常规宏观应变在极限应力上的功。同一组最优者内可对所有交叉点和三方向求和。


[StarTrace (2)–(4)](proofs/StarTrace.md) 在每个内点得到六条力臂的全变差极限，臂力为原尺度线上强度的 BV 单侧迹。截力原子等于一边各臂的法向分力和。[StarMarks (2)–(3)](proofs/StarMarks.md) 的各臂真实投影分布有单侧弱迹，各朝外投影一阶矩之和为零。前者只用零散度和三晶向，后者使用非负实际平衡及匹配。


[RowFilters (1)–(6)](proofs/RowFilters.md) 给两个斜投影的同排极值测试、第三向负变差收缩及同向加权振幅界。[FanTransfer (2)](proofs/FanTransfer.md) 给实际截口的上行正尖峰量，代价为 $C(gR+(h+1)/L+M)$，故可越过有多次传力的 $o(m)$ 格步交叉区。这里 $R$ 是测试区大小，$h$ 是横向检验步数，$M$ 是体力总模；这三者在该文另定。

[LoadQuantiles (3)](proofs/LoadQuantiles.md) 用 $O(N)$ 张追加的分位排和极限排间荷载控制真实标记的加权绝对误差，空间积分至多 $C/\sqrt N$。不要求法向截力无原子。[LocalChords (2)–(4)](proofs/LocalChords.md) 对任一晶向的内段，令 $\Phi=\beta^{-1}\int(z-\max(U^-,U^+))_+\,d\nu_x$，则 $D\Phi+p_{>}\,dx\le 4B\beta\Phi\,dx+6B\Lambda_a$。在无原子的整翼上所有标记都等于两侧横移迹。

[ChordBalance (15)–(16)](proofs/ChordBalance.md) 用实际水平平衡支付弦的剩余，保留所有未抽取排的合计横荷载。[DiffuseWings (1)–(2)](proofs/DiffuseWings.md) 对任意固定 $G>0$ 排除了无原子法向截力下的整条中央翼横功。在 $q>0$ 的每个区间，两侧宏观横移迹相同且为常数。无需排除移动开口。

[ChordSigns (2)–(4)](proofs/ChordSigns.md) 在纯斜路的任意有限排表间只保留全段的正负号数。对任意非减 $1$-Lipschitz 截断，可将被截部分的斜号取共同平均，按经过横步的排计端值，每排至多计两次。草稿 (c) 中若剩余已扣去横步增高，就不可再扣一次。

[UnequalCuts (2)–(3)](proofs/UnequalCuts.md) 只要法向力原子不落在横移单侧迹自身的跳点，墙端按该文 (1)，则 [WingTraces (2)](proofs/WingTraces.md) 的奇异截力项可删。该文 §5 允许无原子的奇异力，但移动开口的检验需按 $dx+d\Lambda$。

[ClippedMoment (3)](proofs/ClippedMoment.md)、[WingSweep (1)](proofs/WingSweep.md) 去掉错配上限。若竖向截力有密度且本线本翼有正横功，在厚度 $O(r_m)$ 中至少有 $c/r_m$ 条不同的排，各有一段参考横长 $O(r_m)$，真实水平距增加 $\ge cg$，横投影两两不交，开口的 $O(r_m)$ 邻域覆盖正长度。允许功分散到无限多条排。单有投影约束能造出这种开口，见 WingSweep §4。

[RowMoment (2)、(4)](proofs/RowMoment.md) 在一排任意一列断开，得到该排荷载乘它与上侧横移迹的差不超过 $\beta(P_{>j}+e)$，下侧亦然。[WingRelay (1)–(3)](proofs/WingRelay.md) 对绝对连续的竖向截力，正量横功要求 $4\beta\int_{\{p>0\}}J>1$。特别地只可能有有限多条这样的线，$\lim mg\le\sqrt3/2$ 时没有。$J$ 在此是两侧法向位移差。保留了奇异截力的误差，不包括 $|w|=D$。

[TwoTails (2)–(3)](proofs/TwoTails.md) 对任一 $|t|<D$ 的翼，在贴住指定水平排的截口再计其正向增高，得到其上、下方各自的功都不小于本排功减 $4B\|\Lambda_s\|+o(1)$。若截力有密度，则任意 $2r$ 条实际排之外还要有至少 $2^{-r}$ 比例的横功。

[WingDiamond (2)–(3)](proofs/WingDiamond.md) 对第一深窗满足同点数退让比较的任意错配序列，把一翼 $|w|<D$ 内的正横功归到距墙之和小于 $2a$ 的口对。对 [WallRoutes](proofs/WallRoutes.md) 的格场可使反序量 $d_0/\lambda\to\infty$ 且沿路累计投影增量为 $o(d_0)$。反序会在中排和相应的端口列对上留下代价。不保证反序量有固定下界。仅比较较小能量的右迹。

[RayWings (1)](proofs/RayWings.md) 在 $M=O(m^{-\nu}),\nu>1/2$ 时，把超额路径必须承担的弯曲功限制在切向 $O(m^{5/6})$、法向 $O(m^{2/3})$ 的框中。[RecordRows (2)、(6)](proofs/RecordRows.md) 沿法向单调的实际路径只取首次越列的站点，排除横向来回折返造成的额外项。[SlantRecords](proofs/SlantRecords.md) 在 $M=o(m^{-2/3})$ 时排除固定正量的超额入射。仅对第七宽度的邻域推出 $E g B_{\rm far}>(2+\epsilon)B_y$ 时 $B_y\le C_\epsilon m^{2/3}$（原得分归一化）。

[RayWidth (1)](proofs/RayWidth.md) 对任意 $M=o(1)$ 将超额路径限制在法向 $O(m^{3/4}\log^2(2m))$ 物理带内。[RaySwitches (1)–(3)](proofs/RaySwitches.md) 在 $M\le C m^{-\nu},0<\nu\le3/8$ 时，将超额投影保留到 $|x|\ge3 m^{1-\nu/3}\log^2(2m)$ 外侧的最后、最初换排处。$\nu=3/8$ 时两点之间必须是无转步的真实链。其总切向短缺 $K$ 从 $cg$ 到 $O(m^{-1/2}\log^{-8}(2m))$。[RayLabels (1)–(2)](proofs/RayLabels.md) 进一步得到中段逐点同排，且若 $Y\le S$、$S(M+m^{-2})=o(1)$，两端可取在固定截排，$K=O(g)$。

[WingTraces (1)–(3)](proofs/WingTraces.md) 对任意错配、每个 $|t|<D$ 的两侧断排，横功只可能在 $x\le1/2-R-|t|$ 上。对每翼，若两侧横移的左右迹在截力几乎处处都吻合（墙端含零），则整翼横功为零，截力有密度的地方连法向迹差也为零。允许在斜切高度取线。证明把实际受力路径配到任意截力测度，只对有密度部分作全格位的局部一致估计。

[LinePower (3)](proofs/LinePower.md) 将三向实际弯曲功限制在可数条直线上，功密度 $p$ 满足 $2p\le q(J-d)^2$ 及 $p/\rho+\sqrt{p/(2q)}\le J$，其中 $J,d$ 为该线上位移的法向增量及缩放后的切向差的模。[StrainPower (2)–(3)](proofs/StrainPower.md) 由一次光滑化后的功同时支付全部线的下界。对仅有竖移的区域，若边界读数一致则排除正量功。适用于中央开带的孔外紧集，无小错配条件。

[CentralCut (2)–(3)](proofs/CentralCut.md) 对趋向中央线的任意两截排，$B_y=1$ 时横功至多 $1-2/(1+\sqrt{1+8\beta(1-2R)})+o(1)$，$\beta=\lim mg/\sqrt3$，不要求 $.51$ 门槛。正功要求同一翼的截力同时含原子和绝对连续部分。无体力和高压真实平衡均可。只估这条带内的功。

[SlantLayers (4)–(6)](proofs/SlantLayers.md) 在没有墙锚的斜夹层，用全部近直链排除高额的横穿流。[SlantPairs (1)–(2)](proofs/SlantPairs.md) 配合不同尺度实际截力，将超额入射的排除门槛改为 $M\le C m^{-3/4}\log^{-3}(2m)$。在第七宽度附近，$Eg B_{\rm far}>(2+\epsilon)B_y$ 时有更强的 $B_y\le C_\epsilon m^{3/4}\log^3(2m)$。

[RayColumns (3)–(4)](proofs/RayColumns.md) 把超过出射值的斜向流量限制到同一参考排的实际接触链，按不同链的法向振幅有 $\sum H_P^3=O(1)$。[RayBundle (1)–(2)](proofs/RayBundle.md) 排除 $M\le C m^{-.95}\log^{-5}(2m)$ 时这类超额占有固定流量。只在第七宽度附近，$Eg B_{\rm far}>(2+\epsilon) B_y$ 的真得分平衡须有 $B_y=O_\epsilon(m^{.95}\log^5(2m))$。这收紧 RayLoss (7)，仍不能排除首段的所有高压。

[ArcThreshold (1)](proofs/ArcThreshold.md) 同时确定六段弧的占位，厚度 $m^b$ 管内例外为 $O(m^{1-b})$，$b>0$。在每个实际最优者中，[MatchedSteps (1)–(6)](proofs/MatchedSteps.md) 得到 $D=\lfloor m^{b/12}\rfloor$ 时至少 $cm/D^5$ 个独立同形台阶，宽 $D^2$，高 $D$。每级左下真接触必有。任意同点数多窗之间保持片内接触移植只需线性接缝平移，该安全版本严格亏分，满足开半平面跨界条件的块本身不承载自应力。

[ArcPower (1)、(8)](proofs/ArcPower.md) 在六个晶向切点各自的充分小固定弧上，深度至多 $m^{1/10}$ 的站点总离格量、固定深度以上原 Delaunay 三角形的带深度权边长误差均为 $O(m^{1-\delta})$，其中 $\delta>0$。用 [StepSeams](proofs/StepSeams.md) 控制整排平移的实际费用，含切点，允许非晶格、缺口与自由边。只在有界亏损的闭值全局最优者上断言。

[ArcOrder (1)–(2)](proofs/ArcOrder.md) 对有界亏损闭值全局最优者，在六个切点附近的固定小弧上，距真实连续孔边固定厚度内全部站点的离格距离和为 $o(m)$。若排除切点的任意固定小邻域，可允许厚度 $\exp((\log m)^a)$，$0<a<1$，上界为 $O(m/\log\log m)$。用 [ArcLift (5)](proofs/ArcLift.md) 的真实等点数竞争者及 [SeamTerms (1)](proofs/SeamTerms.md)。不控制个别点上的受力。

[TiltTransport (1)–(7)](proofs/TiltTransport.md) 对任意有限单位分离点团存在到所挡格位的单射，沿一个指定格法向的纵深收益至少是实际总配距的正固定倍。挡位半径缩到 $1-h$ 时另付 $O(h N R_A)$，假设 $h N$ 充分小。全局最优者在整个固定小角邻域满足阻挡直径下界 $c_\zeta\min(h^{-1/4},m)-10$，$h=0$ 时任意小的非零离格也有宏观直径要求。[整数核验及单点反例](proofs/TiltTransport.md) 表明不能由小格样本推测系数 $1/2$。

[DepthError (1)、(7)](proofs/DepthError.md) 对任意大小的纵深亏损都给截断配距绝对和界。由此 [ReachScale (2)–(4)](proofs/ReachScale.md) 将离格大时的阻挡直径提高至 $c\min(h^{-1/4},\rho^{-1},\sqrt m)-10$，一次实际竞争者即足够，也给梯形任意层数的允许例外点版本。这里按补位阻挡计算，无需承载。

[BlockedDepth (1)](proofs/BlockedDepth.md) 给任意单位分离点团和它挡住的三角格位在六个格法向上的全部有序前缀比较。四点反例排除强加逐点局部重心分配。[ReachReset (2)、(6)、(7)](proofs/ReachReset.md) 用实际可行替换推出必要扩张。距切点单位尺度 $\rho$ 内的离格 $>1/3$ 站点在门槛 $h$ 上有阻挡路径，直径至少 $c\min(h^{-1/4},\rho^{-1/2},m^{1/3})-10$。不假设底排和两翼完整，不要求事先存在力。

[CapPotential (1)–(3)](proofs/CapPotential.md) 消去 CapReset 首次配对的整块宽度。用受方经验势选末排，不作位移近似。固定层数、底边和侧边精度 $O(1/m)$ 且能以 $O(1/\sqrt m)$ 接回时，宽度可达小常数乘 $\sqrt m$。

[DepthStability 定理 1](proofs/DepthStability.md) 将有底排时的小纵深亏损转为对全部格位的位移绝对和上界，常数与长宽无关。[CapReset 定理 1](proofs/CapReset.md) 对有底边和两侧接回条件的真实孔尖片，允许内部完全未知，用真实梯度及两次可行替换排除非格接触。

[FreeRamp 定理 1](proofs/FreeRamp.md) 无预置点的横向周期半平面也有尖锐加权上界。整数周期 $L$、$aL+b$ 个点的最小总纵深为 $La(a-1)/2+ab$。$a\ge1$ 时只有三角格上的满排和末排残段能达到（末排可任取格点）。任意一个截断高度的亏损控制整条底排的高度和横距绝对误差。

[RampPacking 定理 1](proofs/RampPacking.md) 解出横向周期整锚排的任意层堆积。按理想排高计的纵深 $y$，$aL+b$ 个新增点的最小总纵深精确为 $La(a+1)/2+b(a+1)$。式 (1) 还给任意实数高度的截断上界，式 (2) 给每一层内侧的三角形边长余项。使用 [整数区间证书](certificates/ramp/median.cpp)，允许非晶格及缺陷。

[TwoSlantReset (2)–(5)](proofs/TwoSlantReset.md) 在原边长、原点数下把可接回的两组向外步和真实得分改变量直接联系。内部斜步都接触时只需支付连接外锚的末步间隙，微扰小且两斜向步连锚都接触时，受方全局最优者必须逐点重合。[MedianCut (1)、(4)](proofs/MedianCut.md) 给末层的尖锐上界和内部层的中位计数恒等式。

[SlantFan](proofs/SlantFan.md) 在同一点数的三窗放入二维弯折块，取得 $o(n)$ 分差、真实体力下的内部严格局部最优和任意大的尖端荷载。放开支点后可严格改进。用 [slant_fan.py](certificates/slant_fan.py) 精确核验 117 组。[NormalWork (2)–(8)](proofs/NormalWork.md) 对任意真实外部平衡证明，满足单向条件的内移折块及分层组合只有 $O(c_f/m)$ 的平方功，不能承担 RayLoss 的过量墙力。

[FiniteRepairs (1)、(5)](proofs/FiniteRepairs.md) 对任一实际可行构型和任意局部改点，在相同间距、相同点数下控制真正的分差。孔内过深点和孔外可插空位可以相加。[BentPatches (1)–(3)](proofs/BentPatches.md) 应用于同范数三窗。即便分别平移孔尖、作小角度旋转和分 $P$ 段，若保留两侧窗的局部占据与空缺图案，宽 $L$ 的拼接与受方全局最优值仍有至少 $cn L^5/(P^4m^3)$ 的分差，$C_*\sqrt m\le L/P$ 且 $L=o(m)$。其余位置允许任意调整。改变足够多点、弯曲重定位及单独搬移受力链不受这个结论限制。

[WindowClipping (5)–(6)](proofs/WindowClipping.md) 从左右窗复制真实接触，按受方的连续孔边剪裁，严格断开新旧接缝。$C_*\sqrt m\le L\le c m^{2/3}$ 时所得同点数可行者有精确量级 $\Theta(nL^3/m^2)$ 的分差。下界由一次有限平移和真实得分凸性给出。

## 完整排带的压力功

[FrontLevels (2)–(6)](proofs/FrontLevels.md) 在 $R_7$ 的双前沿极限，把竖流的换区按每个中间高度结算，得到例外排累计流量的 $L^1$ 约束。单独一条重排在缩到同一时刻的带中占据正比例而其余整排合力可略时，若跨中间高度带的往返数有界，则左右份额必为 $h:1$。证明使用实际力、二阶可行单点替换（单点附加结论）与 $h^2$ 的无理性。有限核验见 [front_levels.py](certificates/front_levels.py)。

[RayTransfer 定理 1](proofs/RayTransfer.md) 和 [RayLoss (2)–(3)](proofs/RayLoss.md) 跟踪斜切线上的受力位移。入射投影超过出射上界的固定正流量必须在任一固定切点邻域支付 $\gtrsim g$ 的法向平方功。在 $R_7$ 附近，[RayLoss (6)–(7)](proofs/RayLoss.md) 把非零自应力的远墙比上限压到 $2+\epsilon$，真实平衡超过此比值则 $B_y=O(m^{3/2}\sqrt{\log m})$。已更正 [GrazingPorts §2](proofs/GrazingPorts.md) 固定横宽时起始截线的适用性。

[DelayedWaves (2)](proofs/DelayedWaves.md) 在亏损与小退让右迹相差 $o(1)$ 时排除外部完整带上正测度列的同时跃升，含墙端，并给出水平达到时间的斜率下界。使用 [PairedRows (7)](proofs/PairedRows.md) 处理有限排距的换序，[ForwardWork (1)–(2)](proofs/ForwardWork.md) 给出任一完整排段传出的竖力增高功 $A\le EgB+o(1)$。两项都适用于 $1.29$ 和 $R_7$ 附近的第一深窗。有限替换检查见 [delayed_waves.py](certificates/delayed_waves.py)。

[StrictTables (1)–(2)](proofs/StrictTables.md) 用分组放大波证明全过程整表容量严格增加。低水平反力 $B_x=o(mB_y)$ 时，两张表的共同零区和中央截力支撑的指定加宽都至多 $2\sqrt3R$。核验见 [strict_tables.py](certificates/strict_tables.py)。

[StableRoof (2)](proofs/StableRoof.md) 在先固定 $G=\lim mg$ 取临界极限、再使 $R\to R_7$ 时给出两侧尖区的加权强收敛，邻域可先于算术常数选择。[NormWork (1)、(5)–(7)](proofs/NormWork.md) 得到同范数的多窗积分界及两条斜切线处的力条件。上墙反力积分可以按共同范数的倒数缩小，连续损失换算仍可恰好消去该因子。

## 第七个精确宽度的全局最优值

[CentralRoof (2)](proofs/CentralRoof.md) 只用可行性与有界亏损。接表至中央孔尖的完整带中，截在 $1+c$ 后的竖移用尽三角区的全部高度，其中 $c>0$ 解 $(1+c)^2+c^2=E_7$。跨过孔尖后给出单位面积上的得分损失下界。[SevenRecovery (1)–(3)](proofs/SevenRecovery.md) 给出达到下界的有限网，同时解决早段七个小步在最优极限中的位置。其构造只要求 $M\to\infty,\ M^2=o(m),\ M|R(b_{mn})-R_7|\to0$ 及能量在指定低侧。见 [独立核查](certificates/seven_recovery.py)。

[PowerTables (1)–(3)](proofs/PowerTables.md) 把有界亏损构型送到**原孔**的宽 $m$ 排高表，能量退让 $O(m^{-\gamma})$，任意 $\gamma<1/9$，另有允许亏损增长的版本。在 $R_7$ 附近用光滑上界时可以取 $\gamma<1/6$。在 $|R-R_7|=o(m^{-2\gamma})$ 时 [SevenRecovery (4)](proofs/SevenRecovery.md) 也给出相同幂次的下侧及相应斜率支撑点的唯一外部极限。

[MovingRows (1)–(2)](proofs/MovingRows.md) 和 [FrontBalance (1)–(3)](proofs/FrontBalance.md) 用固定孔外完整性，适用于第二段任意内闭时间区间。无需排除稀疏整排重载，即有 $H_I=E_7 g B_R+o(1)$ 及竖流在两截面换区的精确加权式。

## 同点数的整数关系

[NineGrids 定理 1](proofs/NineGrids.md) 在每个充分大的 $n$ 上构造同范数、模任意固定整数相同的一列网格。任意三个编号均可用正有理数权重同时消去两排数。只用两种分类时五窗足以保证同类三元组，等距版本用九窗。见[核验](certificates/nine_grids.py)。

[OrderedPower (1)–(3)](proofs/OrderedPower.md) 将 InnerGate 的固定比例加强为渐近全量。任意连续一段链的横流，乘 $2\sigma$ 后至多等于段内有障碍层的容量加 $O(m^{-1/10000}P_*)$。可同时控制全部前缀。使用允许共用端链的相邻带。

[ChainComparison 定理 1、(4)–(5)](proofs/ChainComparison.md) 给出网格两轴完全消元后仍存在的受力排错位。带高度的三窗测度无法抵消，标量残差可在独立链模型中精确抵消。见[有理核对](certificates/chain_comparison.py)。

[InsideCuts (1)](proofs/InsideCuts.md) 的截力下界超过最内矩形内得分梯度总量的阶。[SideSag (1)–(3)](proofs/SideSag.md) 从截下的各链曲率测得两侧向孔内偏移，继而在有厚度的外部矩形取得带符号的回格一阶增益，至少 $c m^{-7/375}(\log m\log\log m)^{-7/6}$。用的是 InnerGate 小上墙力假设。回格未证明可行。见[有理指数核对](certificates/inside_cuts.py)。

[ShallowPower (1)–(2)](proofs/ShallowPower.md) 在 $Y\lesssim m^{.890}P_*$ 时独立压缩高度。保留横宽 $O(m^{.864})$ 的两尖矩形，供功高度改为 $O(m^{.700})$，截力下界不变，区域体力降到 $O(m^{.453}P_*)$。见[有理检验](certificates/shallow_power.py)。

[FallingCut 定理 1](proofs/FallingCut.md) 在高分全局最优者的原网格打开水平缝。上尖物理宽 $O(m^{.85})$、高 $O(m^{.700})$ 的核心内，可指定一条水平线，下方整体下移 $m^{-.570}$，上方不动，连同外部补偿得分成本至多 $O(nm^{-.020})$。见[首过次序核对](certificates/falling_cut.py)。

[TipRefill (1)](proofs/TipRefill.md) 在贯穿链以下重铺到自由边，允许斜向侧界缺格。距尖高度 $O(m^{.545})$ 内的链下，横宽 $O(m^{.7725})$ 上带权几何费用至多 $O(m^{-.020})$，适用于真实闭值及右迹最优者。结合外围余量，[LowPower (1)–(2)](proofs/LowPower.md) 把不高于 $C m^{.525}$ 的坏层截断正功之和压到 $O(m^{-.001}P_*)$。见[侧界步和指数核对](certificates/tip_refill.py)。

[MiddlePower (1)–(2)](proofs/MiddlePower.md) 给 $B_x\le C(m^{1.111}M+m^{1.110}Y)$。这是无需去除例外点数的估计，尤其 $1.111<1+1/9$。对 $.111<\nu<1/9$ 的正则高压层，任一真实得分平衡都有 $B_y>m^{\nu-.110}$。[TieredRefill](proofs/TieredRefill.md) 先把低层上端推到 $m^{.556}$。[AnchoredDisks](proofs/AnchoredDisks.md) 分带筛盘到端链高度，跨全部相邻带仍保住总半径。[AnchoredGaps (1)](proofs/AnchoredGaps.md) 跨带连算斜投影，用盘边界付辅助表费用。见[有理检验](certificates/middle_power.py)。

[AllPressure (1)–(2)](proofs/AllPressure.md) 以 $\max(X/m^2,M/m^{.889},Y/m)$ 作总量，孔尖局部功有 $m^{-.0001}$ 的节省。全域 $X\le C_\epsilon(m^{1.1109}M+m^{1+\epsilon}Y)$。见[有理指数检查](certificates/all_pressure.py)。[AllTips (1)–(5)](proofs/AllTips.md) 在每个点数起始段将 $m^{1+\epsilon}Y$ 改为 $mY$，一次控制全部合格网格的连续损失。高压层的所有真实平衡满足 $B_y\ge c_*p/m$，两尖贯穿链的弯曲功至多 $C m^{-1-.0001}B_y$，例外连续损失合计 $O(n^{-(\xi-\nu)/2})$。

[SlantSwap (2)、(9)](proofs/SlantSwap.md) 在普通高度完整翼段去掉 StackLimit 的格位一致可积条件。若 $e^{\beta L}<5/4$ 且一排有正量功，极限截力必有墙原子或与横移跳点重合的内原子。任意固定 $\beta$ 有二尾差控制。见[换序核验](certificates/slant_swap.py)。

[RowLevels 定理 1](proofs/RowLevels.md) 把普通高度的同位原子判据推广到任意固定 $0<\lim mg<\infty$，不需要端高度限制。无异常原子时每个受力排在 $q_j\,dx$ 几乎处处等于两个尾横移。见[水平集核对](certificates/row_levels.py)。

[SeventhRadius (2)](proofs/SeventhRadius.md) 将首层的显式几何范围延至 $r=\sqrt{b/\pi}\le.0026$，使 $R_7=T-2/7$ 可用于原孔。[SeventhForce (1)–(4)](proofs/SeventhForce.md) 因此在 $R_7\le R\le R_7+10^{-10}$ 证明起始一段内全部平衡的 $B_y\le C(c_f+B_x/m)$，包括自应力。适用于九窗同范数选取，任意固定 $mg$ 正紧带。这里 $1.320<E<1.321$。见[有理核验](certificates/seventh_radius.py)。

[SeamSplit (2)、(6)](proofs/SeamSplit.md) 对逼近精确点的任意两表证明末端分侧，把高值传回真实切排。[OuterShare (1)](proofs/OuterShare.md) 用左右分流与带内功证明 $B_y\le C(c_f+B_{\rm far}/m)$、$B_{\rm far}\le Cm(B_y+c_f)$，$B_{\rm far}$ 只计 $|w|\ge .002$ 的一面竖墙。可在 $R_7$ 两侧的一个固定邻域使用。见[价格核验](certificates/seam_split.py)。

[TwoFronts (1)、(4)–(5)](proofs/TwoFronts.md) 给出 $R\to R_7$ 时任意表对上两种排的极限计数、顺序和末段两处分界的唯一位置。实际网格也有离分界的常值区。见[顺序核验](certificates/two_fronts.py)。

## 同点数的外部完整性

[SameTransfer (1)](proofs/SameTransfer.md) 比较同一个 $n$ 的源端实际得分和 $E-m^{-\kappa}$ 处的全局右迹，保留任意固定外部正缺数的势费用，$0<\kappa<1/9$。核心是 [CapTrace](proofs/CapTrace.md) 中两侧分别向近墙缩放及孔尖逆推，和 [CollarScale (3)–(4)](proofs/CollarScale.md) 的选层与横带估计。

[AllClean 定理 1、2](proofs/AllClean.md) 对每个充分大的 $n$、全部合格网格同时给出幂次深窗，在起始 $z_h>0$ 单位损失中所有最优者在离孔至少 $h$ 处匹配到 $C_h/m$ 物理误差。也适用于整段预选斜率的所有近极小构型，不再删去例外点数。$0<c_0\le mg\le C_0$ 任意固定。尚未控制趋近孔边的缺格及所有上墙力。

[AllWings (2)](proofs/AllWings.md) 给出两翼三次方预算，适用于该序列的所有近支撑极小构型。若另有 $mg\le.51$，起始固定正量损失中所有非零自应力、大上墙力平衡均需通过整链流及跨排传力检验，仍未排除较小上墙力。

[EmptyColumns (3)、(7)](proofs/EmptyColumns.md) 把 $B_x=o(m B_y)$ 的大反力极限转成两表同时空列并压缩表宽的约束。当 $R\le .00025$，若真跳自应力的 $B_x/(m B_y)$ 很小，或实际平衡的 $B_y/(1+B_x/m)$ 很大，起始段中央截线几乎全部竖力须集中在总长小于 $.009$ 的有限段内。段数允许依赖孔带。

## 固定正空洞

设 $\alpha=\sqrt3/2$。存在 $\delta>0$，任取 $1-\delta<a_0<a_1<1$ 及 $0<c_0<C_0<\infty$，当整数 $m$ 足够大且
$$
 k,n\in\mathbb N,\qquad g=m-\alpha k,\qquad
 c_0\le mg\le C_0,\qquad a_0\le\alpha n/m^2\le a_1
$$
时，有只依赖这些区间的 $\lambda,c,C>0$，满足以下断言。

1. $I=[(m+\lambda g^2)^{-1},(m-\lambda g^2)^{-1}]$ 完全位于可行间距内部，且 $t/T_n$ 一致小于一。每个闭约束全局最优者都有固定正半径的中央空洞。全区间无真跳。
2. 在 $t_0=1/m$ 处有
   $$
      F_n(t_0)-F_n(t_0+h)=A_{n,m}\sqrt h+o_{n,m}(\sqrt h),
          \qquad c n^2\le A_{n,m}\le C n^2 .
   $$
   这是对每一固定点数的全局最优值作的右侧展开。没有主张余项在整个 $I$ 一致。
3. 在 $I$ 中，$t_0$ 左侧的总损失为 $o(n)$，右侧介于 $cn$ 与 $Cn$。在右侧的每个正则点，归一压力 $-tF_n'(t)/n^2\ge c/\sqrt\sigma$，其中 $\sigma=m-1/t$。整个右半窗 $0<h\le(m-\lambda g^2)^{-1}-1/m$ 上一致有
   $$
         c n^2\sqrt h\le F_n(1/m)-F_n(1/m+h)\le C n^2\sqrt h .
   $$
   两端是常数倍估计。每个 $1/m$ 处全局最优者都可在单位方形移动各点至多 $C\sqrt h$ 以达到所要求的间距。
4. 用移位连分数网，对每个固定 $r$ 及所有充分大的 $n$，能在指定面积带找到 $r$ 个不同整数 $m$，$C_0$ 可取依赖 $r$ 的常数。这证明 $V(n)\to\infty$，从而回答[论文 V](../jumps/paperV-body.tex)提出的 $K$ 无界性问题。
5. 先固定 $m^2-3q^2=1,k=2q$，则 $mg\to1/2$。例如取 $c_0=1/4,C_0=1$，以上结论在整段 $\Theta(m^2)$ 个整数点数上同时成立。特别地，共用一个间距的竖直折点可有正比例多的点数。

证明见 [RootTurns](proofs/RootTurns.md)、[ContinuousTurns](proofs/ContinuousTurns.md)、[ForcedStrip](proofs/ForcedStrip.md) 与 [UniformOpening](proofs/UniformOpening.md)。同一窗口不能由这些折点的个数推出真跳数。

## 任意固定正错配的实际修补

[ConeRepair (1)–(2)](proofs/ConeRepair.md) 在 $0<c_0\le mg\le C_0<\infty$，$m^{-\gamma}\le\epsilon\le\epsilon_0$、固定 $0<\gamma<1/6$ 时成立。任一 $d\le c_*\sqrt m\,\epsilon^{9/2}$ 的见证，降低 $5\cdot10^5\epsilon$ 能量后同点数右迹亏损有界。若目标孔的斜向支撑值至少增加 $12\epsilon$，可用 $c_*\sqrt m\,\epsilon^3$。放宽网格带的关键是横向系数 $1-2\lambda$ 与竖向系数 $1-\lambda$ 的相容性。接头数通过 (11) 单独付费。

[PowerLayers (1)–(3)](proofs/PowerLayers.md) 在同一点数对上述网格求和。首单位内低压力 $p\le m^{1+\nu}$ 承担的连续归一化损失总计 $\le C n^{-(\xi-\nu)/2}$，其中 $0<\nu<\xi<1/9$，取宽度 $\asymp m^{-\xi}$ 的内窗。在自然密度一集上可另取 $5/32<\nu<\xi<1/6$，把 $B_y\le m^\nu$ 的部分也计入，总计 $\le C n^{-(\xi-\nu)/4}$。后一种窗的前 $z_h>0$ 单位损失有离孔 $h$ 外完整匹配。该结论适用于任意固定 $mg$ 正紧带，仍未排除同时高压。

[EighthCut (1)–(2)](proofs/EighthCut.md) 对每个充分大网格及每个有界亏损的全局最优者，给 $B_x\le C_\epsilon m^\epsilon(m^{9/8}M+mY)$。正则点上 $D'\le C_\epsilon m^\epsilon(m^{1/8}+B_y)$。在 PowerLayers 定理 2 中可以改用 $1/8<\nu<\xi<1/6$，仍包括 (3) 与两尖局部功。这里没有对 $B_y$ 本身作上界。

[FrontTrades (1)–(5)](proofs/FrontTrades.md) 对 $n\ge5$ 给出强目标像恰有 $J(n)+1$ 个分量、$hR_n(s+h)\to F_n(s)-F_n(s+)$ 及任意阈值的带原子交换率尾部恒等式。[OpenPatch (1)–(8)](proofs/OpenPatch.md) 的共同相对余量在指定得分 $y$ 下为 $\asymp(F_n(t)-y)/n^2$，允许的得分差至 $c n^2/m$，要求 $d_{\rm cl}(t)$ 有界。取 $t=G(y)$ 使余量正的等价条件成为一个无接触内点的存在性。首单位上 $n$ 倍余量的积分与各截断跳幅平方和同阶。

[ScalarBridges (1)](proofs/ScalarBridges.md) 保持指定的有限个闭值和全部指定开窗两端所用的迹，能把各窗内所有真跳同时抹成连续下折，所改间距总长可任意小。它只反驳由所列标量输入推出真跳的论证。

[SinglePort (1)](proofs/SinglePort.md) 对任一最短贯穿链给出两口绝对竖功和 $\sigma r_P$ 的上界 $C_\epsilon m^\epsilon(m^{-53/57}M+m^{-1}Y+m^{-7/171}P_*)$，$P_*=(B_x+F)/m^2$。[SeparatedBands 推论 2](proofs/SeparatedBands.md) 将之用在每个充分大点数的多窗首单位。除总量为负幂阶的正则连续损失外，若有平衡 $B_y\le m^\omega$，则同一全局最优者须有 $\ge m^\lambda$ 个两两分开的闭带，各有一族嵌套的实际接触延拓障碍。可取 $0<\lambda<7/171$，$0<\omega<1/9-\lambda$，不限制 $mg\le.51$。

在单个内矩形，[ColumnCollapse](proofs/ColumnCollapse.md) 把压过例外盘的显式费用从 $B^2 Z'/m$ 改为 $B^{3/2} Z'/m$。[SignedShort](proofs/SignedShort.md) 允许完整标号但不满接触的短层。[DoubleTurns](proofs/DoubleTurns.md) 在 $hH=o(1)$ 的干净层把转点横排误差分摊到至少半数排上，得 $e_{pq}\lesssim h^2\sigma+S_{pq}/U+Q_{pq}^2+Q_{pq}/h$。[SparseGaps](proofs/SparseGaps.md) 处理少数很厚或受盘影响的层。

[InnerGate (2)–(3)](proofs/InnerGate.md) 在每个充分大点数的首单位中，取 $.111<\nu<\xi_{\rm win}<1/9$。除去总量至多 $C n^{-(\xi_{\rm win}-\nu)/2}$ 的正则连续损失，若 $B_y\le m^\omega,\ \omega<\nu-.055$，两尖横半径 $4m^{-.127}$、高 $O(m^{-.254})$ 的矩形内实际横截力必须在 $[c P_*\sqrt{m/(L l)},C P_*m^{.508}L]$。在这些高度至少有 $c\,m^{4/7-.508}/L^{8/7}$ 个不共点闭带同时满足整图障碍、传功和内口正功，且 $\sum\sqrt{hN}\ge c m^{.492}/(L\sqrt l)$。此处 $L=\log(2m), l=\log(2L)$。

## 同一点数的多个第一深窗

[CommonLayers (2)–(9)](proofs/CommonLayers.md) 对每个固定 $r$ 和全部充分大 $n$ 选出 $r$ 个物理闭包不交的深窗，能量宽 $h_j=o_r(1)$，$m_jg_j\asymp_I r$。若 $J(n)\le B$，至少 $r-B$ 个固定窗口在除至多 $\sum h_jT_j$ 测度外的共同首单位相对得分层满足 $D'_j\ge T_j$。定理 3 给出假设反例子列的算术分布，不能把 $mg\le.51$ 的跨点数平均套在这些窗口上。

## 更深的急降

令 $E=2(m-1/t)/g^2$。排高表的宽高比容量 $D(r)$ 局部 $1/2$-Hölder 连续，严格或非严格宽高比上界给相同上确界。其临界值 $E_*=D(\sqrt3)$ 满足
$$
                    1.2913021019141568998<E_*\le1.2958203125 .
$$
更紧数值界来自 [TableRecursion](proofs/TableRecursion.md)。先取 $0<\epsilon<1$ 和 $0<\eta<E_*$，再取一个离一足够近、固定且不含一的面积带。对每个充分大的 Pell 网格，该带内所有整数点数在 $E_* -\eta$ 至 $E_*+\eta$ 的同一个区间，扣掉左端跳幅后的实际下降至少为 $(1-o(1))n m^{1-\epsilon}$。这一区间的 $t$ 长度是 $(\eta/4+o(1))m^{-4}$。证明见 [TableThreshold](proofs/TableThreshold.md)。

在 [HoleRounds](../paths/HoleRounds.md) 给出的固定幂次带上，$0\le m-1/t\le Dg^2$，$D$ 为足够大的常数，跨点数的总损失为 $\Theta(m^{5-2^{1-j}})$。由 [IntegerPaths 第 2 节](proofs/IntegerPaths.md)，控制平均竖力积分与最短贯穿链积分将足以强迫正密度真跳。这里尚未得到所需的两个上界。

### 固定孔分界和压力

在上述 $mg\asymp1$ 的设置下，孔面积 $1-\alpha n/m^2\to b>0$ 充分小，$E$ 有界。写 $d=1+((\mathcal B_n(\ell)-S)/n)_+$，$R_0$ 是孔在 $(\xi,w)$ 坐标中的 $|\xi|+|w|$ 最大值。若 $\limsup E<\Theta(R_0)$，则右迹亏损 $O(1)$。若 $\liminf E>\Theta(R_0)$，则闭值亏损至少 $c\sqrt m$。见 [SlitTables](proofs/SlitTables.md)。对每个 $\gamma>0$ 可选固定正孔带，使同一网格的九个不交开窗各有至少 $c n m^{1-\gamma}$ 的总损失，每窗均有真跳或连续下折，见 [NineBands](proofs/NineBands.md)。

令 $L=\log(2m),\ l=\log(2L)$，$\sigma=m-1/t\asymp m^{-2}$。对真实全局最优者的实际非负平衡，$B_x,B_y$ 为右墙、上墙反力和。已证明的对象和界如下。

* $d\le\ell^{\epsilon_*}$ 时，正则点取体力 $\nabla S/n^2$ 有 $B_x=o(m^{3/2}\sqrt{d L l}(1+B_y))$。局部量的完整界见 [PortPressure (1)](proofs/PortPressure.md)。
* $d=O(1)$ 时，每个非负自应力有 $B_x\le C m L^{3/4}B_y$，且两个孔尖的一个固定邻域中每条横截线上的竖力至多 $C B_x/m^2$。见 [FacePressure](proofs/FacePressure.md)。
* [GrowingFace (9)–(10)](proofs/GrowingFace.md) 将自应力估计扩至 $d\le\ell^{\epsilon_*}$。任意固定 $\eta>0$ 有 $B_x\le C_\eta m^{1+\eta}d^3B_y$。实际得分平衡的有限截线估计保留起始带平均截力及局部体力，允许例外圆盘总半径增加。
* 令 $M=m^2\max|f_i|$，$Y=B_y+\sum|f_i|$。对 $d\le\ell^{\epsilon_*}$，在外法向接近晶向的六个小弧段，厚度 $\sqrt{d/m}\le\tau\le m^{-\gamma}$ 的管内，实际应力迹为 $O_{\gamma,N}(M\tau+m^{-N}Y)$。见 [CollarStress](proofs/CollarStress.md)。在孔顶下方 $D-w\in[2h,5h/2]$，横半径 $12a$，$h=\lambda a^2$，若 $\sqrt{d/(ma)}\le h$，则 [StartingCuts](proofs/StartingCuts.md) 给平均截力 $O_N(M(a^3+\sqrt{d/(ma)})+m^{-N}Y)$。$N>0$ 任意固定，孔底反射。
* [SignedPorts (2)](proofs/SignedPorts.md) 中，保留的坏夹层在孔尖两侧的端口功总和至多为 $C\sqrt{d L l/m}(Z+H_*Y+C M a\rho)+C(d/m+m\sigma) Z+C H_*M a\rho$。$a\ge mH_*^2$，$10/m\le\rho\le c a^2$，$H_*=m^{-4/7}(dL)^{1/7}$，$Z$ 为孔尖区域内的最大截力。这只控制 PortPressure 的一部分。
* [PowerPressure (3)–(4)](proofs/PowerPressure.md) 在 $d\le\ell^{\epsilon_*}$ 时给自应力 $B_x\le C_\epsilon m^{1+\epsilon} d^2 B_y$，给正则得分压力 $p\le C_\epsilon m^\epsilon(m d^2(1+B_y)+m^{4/3}d(1+B_y)^{1/3})$。$\epsilon>0$ 任取，积分版见该文 (11)。
* [ClampedCuts (2)](proofs/ClampedCuts.md) 把孔尖截力中 $P_*=(B_x+F)/m^2$ 的系数降至 $O(d L/a^4)$。[SlidingPorts](proofs/SlidingPorts.md) 及 [ShellPressure (1)](proofs/ShellPressure.md) 给出 $B_x\le C_\epsilon m^\epsilon(m d^2 Y + m^{5/4}d^{5/4}M + m^{6/5}d^{11/10}Y^{3/10}M^{7/10})$。积分式见该文 (9)，保留实际上墙力的累计量。
* [RowRepair (1)](proofs/RowRepair.md) 在 $c_0\le mg\le.51$，$1.28\le E\le1.31$ 时给 $d_{\rm cl}(E)\le m^{1/1000}\Rightarrow d_{\rm tr}(E-C_1m^{-1/10})\le C_2$。由 [PowerWindow (1)–(3)](proofs/PowerWindow.md)，在 WindowSum 的开窗内部有间距宽度 $\asymp m^{-4-1/10}$ 的开子窗，总损失 $\ge n(m^{1/1000}/2-C)$，正则压力 $p\le m^{11/10-\eta}$ 的连续损失至多 $Cnm^{-\eta}$。该推论对整带一致，包括正 Pell 网格，不假设表容量有定量收敛速度。
* [ShiftWindow (1)–(3)](proofs/ShiftWindow.md) 在同一条件下给出整带平均能量窗宽 $O(m^{-\gamma})$，$1/10<\gamma<1/6$ 任意固定。每个开窗下降至少 $n(m^\beta/2-C)$，$0<\beta\le\min(.001,(1-6\gamma)/10)$。对任意固定 $\nu<\gamma$，正则压力 $p\le m^{1+\nu}$ 所承担的连续损失除以 $n$ 后在整带的平均至多为 $C m^{\nu-\gamma}$。
* [FirstUnit (1)](proofs/FirstUnit.md) 在 $d$ 有界时给出实际压力估计 $B_x\le C_\epsilon m^\epsilon(m^{3/2-3\lambda}M + m^{1/2+11\lambda/2}Y)$，$3/32\le\lambda\le11/96$。取右端参数，有界体力和上墙力时指数为 $37/32<7/6$。对 $c_0\le mg\le.51$ 的整带，固定 $0<\eta<1/18$ 及 $D_0<\infty$，选合适的 ShiftWindow 子窗。只计 $d\le D_0,\ B_y\le m^{1/18-\eta}$ 的正则部分，连续损失除以 $n$ 后的点数平均至多 $C_{\eta,D_0} m^{-\eta/40}$。无跳时前 $B$ 个固定单位损失必须几乎全部由更大的上墙力承担，允许去掉 $O_{\eta,B}(m^{2-\eta/80})$ 个点数。
* [TangentCuts (1)](proofs/TangentCuts.md) 对所有六个晶向切点给出半径 $r$ 上的短段法向截力上界 $C(Mr^2+d L T_0/(m^2r^3))$，$(d/m)^{1/4}\le r\le m^{-\zeta}$，$d\le\ell^{\epsilon_*}$。在四个斜切点有 $T_0=Y$，无全域水平反力项。特别在 $d$ 有界、真实得分的 $B_y\to\infty$ 时，半径 $m^{-1/4}$ 处按 $Y$ 归一的法向截力为 $o(m^{-1/2})$。
* [LevelWork (1)–(2)](proofs/LevelWork.md) 在每个斜切点外侧距支撑线 $[cr,Cr]$、切向坐标绝对值至多 $Cr$ 处，对有界亏损的全部真实平衡，去掉三组各 $o(mr)$ 条标号线，其余切向弯折功至多 $C m^{-1}(M+(m^{-1/16}+r^{1/3})Y)$。$m^{-1/4}\le r\le m^{-\zeta}$。取 $r=m^{-1/4}$，每组去掉比例至多 $O(m^{-1/14})$。用 FirstUnit 的上墙力必要条件，余下功在无跳时的首单位内几乎处处是 $o(gY)$，这里须同时允许点数和损失的渐近例外。
* [WallThreshold (1)–(4)](proofs/WallThreshold.md) 用 [MarkedWork (1)](proofs/MarkedWork.md) 将有界亏损时的实际上界改进为 $B_x\le C_\epsilon m^\epsilon(m^{37/32}M+mY)$。当 $c_0\le mg\le.51$，$0<\eta<1/6$，取 $\gamma=1/6-\eta/100$ 的 ShiftWindow 子窗。其内 $d\le D_0$ 且存在 $B_y\le m^{1/6-\eta}$ 的真实平衡的正则连续损失，除以 $n$ 后的点数平均至多 $C m^{-\eta/50}$。除 $O(m^{2-\eta/100})$ 个点数外，无跳时前 $B$ 个固定单位损失至多 $O(m^{-\eta/100})$ 可以在这部分完成。
* [TangentPaths (1)–(4)](proofs/TangentPaths.md) 在 $M/Y\le C m^{-1/6+1/200}$ 时适用。在斜切点的 $r=m^{-1/4}$ 外侧小块中，切向传力路径可去掉 $O(m^{-1/100}Y)$ 的流量，余下的或在同一例外排沿唯一的接触链横贯，或全程干净且斜步至多 $m^{1/10}$ 个。后者去掉 $O(m^{353/600})$ 个指定横步后，沿途其余横步的法向分量平方和至多 $m^{-1-1/100}$。这里删去的路径仍可带大功。
* [FaceLines (2)–(4)](proofs/FaceLines.md) 用的是非负自应力。对任一极限中央面的非墙边，在其内部紧子段上，实际每一接触步的法向分量模至多 $C/m^2$，整段横向亏长至多 $C/m^3$。四个斜切点处固定小方块有一致法向截力界 $C Y/m^2$，其中所有 $|d_{e,y}|\le1/2$ 的近切向接触合计平方功至多 $C m^{-3/2}\sqrt{\log(2m)}Y$，分量取在局部轴。这里 $d$ 有界，$Y=B_y$ 用方形原轴。
* [ReversePaths (3)](proofs/ReversePaths.md) 将给定两墙改变量所需的最小平均反向位移，等同于逐点有界外力下的最大墙功。无需格标号。按 [ReverseHeights (1)–(6)](proofs/ReverseHeights.md)，有界亏损时全部实际点到参考格最近点的物理距离和为 $O(m)$。取原图的单位接触改成距离上界，四墙改为反向不等式，允许相对最近格点总误差 $C_*m$。在 WallThreshold (4) 的条件下，除同样的点数和损失量例外，垂直加高的上限为 $O(gm^{-1/6+\eta})$。所有合格的反向放置都受荷载加权的平方位移差限制。若能保格并以二值高度使每条规定路径至多一次换值，在 $1.28\le E\le1.31$ 即有 $B_y\le C M$。
* [ExplicitHole](proofs/ExplicitHole.md) 证明 WeightedSurface 定理 1 在 $0\le\sqrt{b/\pi}\le .0013$ 一致成立。在正内点 $R=B/\alpha>2D$，第一层分界适用。四墙输运系数小于 $.59795617<.598$。每个 $1.2958203125<E_c<1.29600$ 都可取某个固定正孔，第一层 $\Theta(R)=E_c$ 且 $\Theta(R+\delta)>E_c$ 对任意充分小的正 $\delta$ 成立。
* [DeepPath 定理 1](proofs/DeepPath.md) 在 $E_c<E_+<\Theta(R+\delta)$ 下给连续竞争路径，$E_-=E_c-C_0\sqrt\delta$，$z=(E-E_-)/(E_+-E_-)$。固定 $\delta,E_+$ 后，全部充分大网格上最小间距恰为 $t_m(E)$，候选得分严格递减，$S(0)-S(z)\asymp n\delta^2 m\sqrt{gz}$。对四个指定小片的平移问题，[CapMotion (5)–(6)](proofs/CapMotion.md) 给相对误差 $O_\delta(\sqrt g)$ 的可行幅度。判别全局真跳所需的是最优值的变化，这条路径在每个固定 $0<z\le3/4$ 已落后 $\asymp_{\delta,E_+,z}n\sqrt m$。
* [SlipCost (5)](proofs/SlipCost.md) 在 $d=O(m\sqrt g)$ 上给六向同时的费用界。第 $j$ 排局部切向步投影小于一的正缺量之和除以 $g$ 为 $K_{\nu j}$，$z$ 为到孔支撑线的外距除以 $\alpha$。若在 $0<z<d_0$ 的各紧子段除 $o(m)$ 排外，均有 $K_{\nu j}\ge a_\nu^2-o(1)$，则 $\liminf \alpha(\mathcal B_n(\ell)-S)/(nm\sqrt g)\ge(\alpha/2)d_0^2\sum_\nu a_\nu|\nabla V_{1-b}(p_\nu)|$。在额外规定每条局部格段净缩短 $ga_\nu^2$ 的问题上，[SharpSlip (3)](proofs/SharpSlip.md) 先固定 $E<\Theta(R)$，再令 $d_0$ 足够小，令 $m\to\infty$ 后首项的误差为 $O_{b,A}(d_0^3)$。即使同时要求这些线段保持逐步单位接触，首项仍可连续实现。
* [FoldPrice (2)–(3)](proofs/FoldPrice.md) 将上式推进到 $a<z<a+w$ 内的逐排缩短。净缩短至少 $gk$ 时，六向中的每一向都需支付至少 $\alpha c_\nu\sqrt k\min_{N\ge1}[(aw+w^2/2)\sqrt N+a^2/(2\sqrt N)]$，这里 $N$ 只取整数，$c_\nu$ 是相应支撑点处的势梯度模。对预先固定的次临界 $E$，[FoldArray](proofs/FoldArray.md) 在局部链上达到该式至相对误差 $O_b(a+w)$。先固定带取大网格，再令 $a+w$ 趋零。没有要求相对带宽有正下界。
* [RayBudget (3)](proofs/RayBudget.md) 给各个方向截断弱极限的预算 $\int_r^{.1}\kappa_\nu\le C_\nu^2/(2\alpha^2 c_\nu^2r^3)$。[EndPaths](proofs/EndPaths.md) 将真实端排高度和的超额与该预算比较。[PriceLower (1)](proofs/PriceLower.md) 对每个固定小正孔、所有竞争者给出 $C\ge c_b\sup_\delta(\delta+v_\delta^2)^{3/2}v_\delta^{3/2}$，$v_\delta=(E-\Theta(R+\delta))_+$，$0\le\delta\le\delta_b$，$C$ 为 $\alpha(\mathcal B_n(m)-S)/(nm\sqrt g)$ 的下极限。取 $\delta=0$ 得指数 $9/2$，$\Theta$ 有有限右上导数时得指数 $3$。
* [MovableRays (6)](proofs/MovableRays.md) 保留同一奇偶类中的逐线比较。[TurnPrice (4)](proofs/TurnPrice.md) 对同侧端点 $X=d,2D<Y<2R+d$ 的实测高度和超额 $s$，给出至少 $\sqrt{\alpha s}\,P_-(a,d)$ 的费用，$a=\max(0,Y-2R)$，$P_-$ 包括整数最小化。横移可借用的水平费用只抵扣水平预算的 $O_b(d^{3/2})$。[PaidBridge (4)](proofs/PaidBridge.md) 给出有限表的反向构造。[EndOpening](proofs/EndOpening.md) 在 $E<D_1((1/2-5R)/(T-R))$ 时达到这个端点问题的最低首项，此时去掉端点条件的全局价格为零。
* [WindowSum (3)](proofs/WindowSum.md) 的窄窗内，在有界亏损部分，若 $B_y\le L^{1/4}/\log L$，且两尖任意固定邻域外的最短链最小流弯曲功至少为 $2\eta\sigma p$，$p=-tF'_n/n^2,\ \eta>0$ 固定，则这些正则点的累计连续损失为 $o(n)$。见 [TipWork §5](proofs/TipWork.md)。

### 转角、刚核与连续损失

* 在固定正孔且 $d=O(1)$ 的第一层，若有刚核，则其中至少 $c m$ 个不同的面须能分别约束中央长边的不同偏角，偏角严格正且不超过 $C/m^2$。纯接触三角形、菱形及只有两条接触的单间隔墙三角面均不计。见 [MirrorAngles 推论 2](proofs/MirrorAngles.md)。
* [ArcSupport](proofs/ArcSupport.md) 约束外排的支撑次序。[RhombusCone](proofs/RhombusCone.md) 中两腰固定的局部三角域有严格正压力。真实方形内能否实现这些固定条件尚无结论。
* [TwoPeriods (3)](proofs/TwoPeriods.md) 的局部闭合方程在加入墙距前，角度与间隔的微分核维数至多二。每个正则解析最优分支上至多两个方程块可动，给定有限性及贯穿路条件时两维均必需。
* 用 [AngleBudget (6)](proofs/AngleBudget.md) 的方程数据集合 $\mathscr S$ 和路径条件 $T\le B$，任意能量段 $I$ 上通过检验的正则损失除以 $n$ 至多为 $C(|I|/m+B\log(2m)\sum_{\mathcal D}q2^q)$。固定方程大小且远离有限代数例外集时可改成 $C(m^{-1}+B)|I|$，见 [RegularAngles](proofs/RegularAngles.md)。没有对全体真实分支假设数据界。

### 局部非接触间隙

* [WeightedKorn (4),(10)](proofs/WeightedKorn.md) 对所有 $d\le\sqrt m$ 的全局最优者给出离散加权 Korn 估计。物理半径 100 内的点对中可取一组，平方间隙 $s_{ij}=|X_i-X_j|^2-1$ 按到经验孔的距离加一求和至多 $Cmd$，任意速度扣掉共同的刚体速度后，其模之和由这些间隙的加权绝对导数和控制。
* [GapIntegral (1)](proofs/GapIntegral.md) 给开窗内实际跳幅的积分下界。若 WindowSum 的窗无跳，至亏损升至 $m^{1/2-\beta}$，点对距离不超过 100 的最大 $|s_{ij}'|/(s_{ij}+m^{-2})$ 对 $E$ 的积分至少为 $c_\beta\log m$。允许逐点选择此最大值最小的全局最优者。该条件可与大上墙力同时要求。
* [LocalPoles (1)–(3)](proofs/LocalPoles.md) 对满足复多项式方程的局部间隙以次数及距复例外集的距离估计相对变化率。若多项式总次数为 $d_P$，区间内只需检查至多 $3d_P^2$ 个复例外值的邻域。例外值不是跳点的证据。

* [ThresholdMotion (2)](proofs/ThresholdMotion.md) 在 $c_0\le mg\le.51$ 给门槛的有限比较 $|e_n-e_j|\le C(m^{-1/10}+\sqrt{|n-j|}/m)$，$e_n$ 用真实闭亏损不超过 $m^\beta/2$ 的能量上确界定义，$0<\beta\le.001$。它允许取一条固定正孔带，临界能量覆盖 $[1.29584,1.29597]$，原孔不趋零。
* 在上述带上，给定任意共同的复多项式族，$1+\sum d_P^3\le L\le c m^{1/10}$，至少 $c'm^2/L$ 个不同点数的开窗内，实际跳幅除以 $n$ 加上未被控制的局部间隙的加权变化乘固定常数，至少为 $c''m^\beta$。见 [ManyGaps (1)](proofs/ManyGaps.md)。无条件下界针对两项之和。
* [InversePressure (6)](proofs/InversePressure.md) 给出开窗内 $T\ge a$ 部分的连续损失除以 $n$ 至多 $(1+O(m^{-3}))\sqrt{2(1+J_I+K_I)h/a}$。$T$ 是以物理得分损失为坐标的反压力导数，含全部实际受力转角的平方和。也可按截断后的压力回升量计费。[TransverseFlow (3)](proofs/TransverseFlow.md) 以静态向量流给出 $T$ 的精确倒数公式。未控制 $T$ 很小的部分。
* [CapacityIntegral (3)–(6)](proofs/CapacityIntegral.md) 在 WindowSum 的第一层开窗上成立。若无跳，除 $o(\log m)$ 的对数损失外，每个正支持 $G$ 的反向能量下界都在 $(E-(E-u)/\sqrt{\log(2m)},E)$ 之内。这批图必须承担至少 $m^{1/2-\beta-o(1)}$ 的普通归一化损失。下界由 [ScoreCapacity (1)、(3)](proofs/ScoreCapacity.md) 的一对凸问题给出。图不允许出现在能量更早的任一可行点集内，包括先多放点再选子集。[SupportGraphs (1)](proofs/SupportGraphs.md) 在被支撑位置给出更早实现强迫真跳的充分判据，允许左右实现取不同模式。
* [SmoothedWork (1)–(2)](proofs/SmoothedWork.md) 在 TangentPaths 高压条件下，对四个斜切点任一无例外工作矩形，全部大流量排的横步平方功为 $O(m^{-1-1/200}Y)$，所有切向路径逐条按 $g$ 截断也有同一个上界。覆盖 $1/6\le z\le1/4$，不限定换排次数。
* [ObliqueDisks (2)–(3)](proofs/ObliqueDisks.md) 在相同压力下允许所有缺陷。按每条路径的 $g+K_P$ 归一，例外盘附近两组斜条外的弯折总份额为 $O(m^{-1/250}Y)$。斜条并的面积占比 $O(m^{-.265})$。有一个共同截口，也有对截口的积分版本。
* [OrderedDisks (1)–(2)](proofs/OrderedDisks.md) 在 $r=m^{-1/4}$ 且有一套坏位覆盖满足 $\mathfrak C\le m^{.15}$ 时，给出 $\int\min(g,K_P(1))\,d\mathfrak p=O(m^{-1-.002}Y)$，计入所有经过例外盘的路径。$\mathfrak C$ 为按法向排号严格递增且有横向距离预算的事件链最大权。
* [WingPackets (2)–(3)](proofs/WingPackets.md) 对 $d=O(1)$、$B_y=1$ 归一后体力趋零的真实平衡，在中央紧子带完整块给出横力排峰值平方和 $O(1)$。普通高度上若一排的 $\sum l_e d_{e,y}^2/g$ 有正下限，必可抽取 $N_m\to\infty$，有固定正量竖力仅在 $o(m)$ 列内、以实际斜接触贯穿上下各 $N_m$ 排。这些列本身的横边功却为低阶。[SquareTail (5)](proofs/SquareTail.md) 用二次矩控制有符号尾段功。[StackLimit](proofs/StackLimit.md) 的离散一致可积性强于弱极限无原子。
* [AtomicGap](proofs/AtomicGap.md) 在 WingPackets (3) 下给出更强的必要条件。取子列，存在 $l_e\ge c>0$ 的单条实际斜接触，距它 $O(1)$ 格内有一条横向格步的水平投影至少 $1+c g$。证明把两个矩放回有限点集测试，不需要在不连续点乘两个极限测度。
* [LoadedGap (1)–(7)](proofs/LoadedGap.md) 构造无限平面 $O(g)$ 扰动和非负平衡，满足之前所需的大荷载、横间隙和负矩差。任意有限支撑速度的最大模被每条格线累计压缩量的上确界控制，常数对区域和间隙一致。因而还可添加任意绝对可和体力，以所有参考线的峰值之和控制新增荷载。没有使用正方形墙。
* [ArmWork 定理 1、推论 3](proofs/ArmWork.md) 在 WingPackets (3) 的普通高度条件下得到同一批竖力路径在一个站点换斜向，质量有正下界。邻近长排向两臂一侧的横移超过该点至少 $c g$。若朝墙或两条射线离孔有正余量，至少一臂有 $c_1 m$ 个完整带端点，其与该点的实际距离超过标号步数 $c_2 g$ 以上。可容许臂上有局部有限缺陷。
* [ProjectedMass (4)–(5)](proofs/ProjectedMass.md) 在 $|\xi|>R+D$ 上以 $\mu=\partial_w v+\partial_xu$ 控制横步平方差。总量至多 $1-2R$，各水平线的弯曲测度至多为 $2\mu$，也覆盖聚到同一高度的任意多排。完整带上对任意 Borel 集成立。
* [OuterWork (2)–(8)](proofs/OuterWork.md) 对上墙力归一为一、得分体力系数趋零的所有非负平衡，$mg\le.51$。上述两外带的正则紧集内全部斜步及横步 $s l|d_x|$ 计到二的部分总功小于 $.60$（取上极限）。另扣最短链最小流后，余下有符号功加 $2\sigma B_x/g$ 的下极限大于 $.40$。
* [LoadedStrip (1)–(4)](proofs/LoadedStrip.md) 给出任意 $L>0$ 的三排精确构型，长度 $L/g+O(1)$，中排内点全部平衡，每条经过横步的路端点竖移相同，横功除以 $g$ 趋向 $4L/3$。对内侧端口任意加分离点仍无法保持非负传力。
* [GapDescent 定理 1、推论 2](proofs/GapDescent.md) 对真实最优者在两翼的未接触上升横步给出选择。按列均匀取样，沿斜线追踪的增高不减，几乎必然遇横接触或向下横移差至少为该增高的一半。
* [InnerArc 定理 1](proofs/InnerArc.md) 排除刚核中央面内侧连续两个格点都没有外支撑。[ArcTransfer 定理 1、推论 3](proofs/ArcTransfer.md) 说明深窗内 $d=O(1)$ 的每个刚核有正比例长的一段弧，其角度在向内逐排传递时始终交错，直至遇到向外缺一对邻接的点。此时实际得分平衡对两条近对径接触各要求 $l\sin\delta\ge c/n$，全局最优性还要求翻过弦后发生严格碰撞。
* [ChainCut 定理 2](proofs/ChainCut.md) 不要求晶格或最优性，$q>30Y$ 的横力必在贯穿链上，含墙流量总变差至多 $3Y$。[HeavyChains 定理 1](proofs/HeavyChains.md) 对第一深窗 $d\le D_0,\ M/Y=O(m^{-1/10})$，证明所有超过 $CY$ 的横力都属于恰好 $m$ 步的贯穿链，扣掉每条链的最小流后逐边荷载都至多 $C'Y$。
* [ExcessChains 定理 2](proofs/ExcessChains.md) 在这个高压力条件下，对实际得分平衡或非负自应力，扣后横力超过 $(2/\sqrt3+\delta)Y$ 的全部边都在有界多条极大链上或本身是固定角偏转。每条这样的链必须在孔外有正余量处接到偏转重载边。这里 $\delta>0$ 先固定，未将链长或功当成有界。
* [HexPins 定理 1](proofs/HexPins.md) 对每个固定偏转、固定归一化荷载下界给出有界个接触的反向六角范数延拓障碍，整数证书至少使用七次有向坐标限制。[NoShortcut 定理 1](proofs/NoShortcut.md) 对全平面净缺一点给出三格坐标的接触路径超额界 $A_i<1,\ \sum A_i<2$，故这类极限内的偏转障碍必须有三色分叉。
* [StarPerimeter 定理 1](proofs/StarPerimeter.md) 与 [NoTripod 定理 1](proofs/NoTripod.md) 把两端路径结论加强到任意三条相连的单位链。三臂末端按三个不同格坐标取和，绝对值比总长多出的量一致严格小于一。深窗中全平面净缺一点极限对应的有限整数障碍必须含两种相反符号的非锚三色出入差。
* [MovingTest 定理 1–2](proofs/MovingTest.md) 设 $n-N\asymp m^{2-\gamma},\ 0<\gamma<1/6$，以目标孔平滑势为测试。源端有界亏损下，外部平滑位移的线性费用及指定缺数代价之和不超过从 $1/m$ 起的真实归一化损失加 $o(1)$。目标端只须构造同相位的外网，物理位移为 $o(1)$ 且总和 $O(m)$ 即有相反方向的线性得分比较。无需假定孔边无集中。
* [WedgeTransfer 定理 1](proofs/WedgeTransfer.md) 取 $mg\le.51$、$1/10<\kappa<\gamma<1/6$ 及 $N=n-\lceil C_*m^{2-\gamma}\rceil$。在 $d=O(1)$ 时 $\mathfrak l_N^+(E-2m^{-\kappa})+\sum q_D L_*(z_D)\le\mathfrak l_n(E)+o(1)$，其中 $\mathfrak l_j$ 是真实 $F_j(1/m)$ 起的损失除以 $j$，可取任意固定外部缺数组。若不计缺数时两端差趋零，则外部紧集上全局最优者必有完整标号和 $O_{\rm loc}(1/m)$ 物理位移。
* [FirstClean 定理 1 及推论 2](proofs/FirstClean.md) 在上述网格每一整段 $\Theta(m^2)$ 个点数上，除 $o(m^2)$ 个外，存在严格子窗。预先给定离孔距离 $h>0$，起始 $z_h>0$ 个归一化下降单位内的所有闭值最优者在该距离外有完整格标号，适用于墙和角。取 $5/32<\nu<r<1/6$，除了 $O(m^{-(r-\nu)/2})$ 的连续损失，只能是真跳或 $p>m^{1+\nu},B_y>m^\nu$ 的正则点。可取跨过 $o(1)$ 个下降单位的一点，在自应力或高压得分平衡下均无固定荷载的固定偏角步，归一化余横力逐边至多 $2/\sqrt3+o(1)$。
* [WingBudget (1)–(3)、(11)](proofs/WingBudget.md) 在 FirstClean 起始损失 $o(1)$ 后先令 $m\to\infty$，再比较不同的充分小固定正孔。中央带的加权横移积分与中心 $2R$ 方块内的位移得分代价均为 $O(D^3)$。同翼两端距近竖墙至多 $1/8$、时间差 $d\in[2D,3D]$、横距至多 $d$ 时，向内高度和至多 $1+CD^2$，到墙距离和至少 $d$ 时至多一。
* [TipBalance (1)–(2)](proofs/TipBalance.md) 在 FirstClean 的固定起始损失段，对 $M\le C m^{-\nu}Y,\ 5/32<\nu<1/6$ 的真实平衡，令 $\eta=(\nu-5/32)/4$。两个固定孔尖邻域内所有最短贯穿链的实际弯曲功之和至多 $C m^{-1-\eta}Y$，整链总功至多 $CY/m$，$B_x\le C mY$。高反力正则段的归一化连续损失至多 $C\int B_y\,dE$。
* [AllExterior (1)](proofs/AllExterior.md) 对起始损失 $o(1)$ 处的自应力及高压真实平衡，取 $B_y=1$，扣掉最短贯穿链最小流，所有固定孔外区域上的格接触功总极限至多 $2\lim(mg)/\sqrt3+C D$，常数对充分小的固定正孔一致。
* [GrazingPorts (7)–(10)](proofs/GrazingPorts.md) 把局部横力有任意固定下界的沿排步延续过六个切点，实际链沿切线的亏长 $o(1)$。两端标号相差整数步，按右端减左端计算的切向位移差非正。水平两尖全部有符号侧口功的上极限非正。非负自应力的四个斜切点侧口功趋零。
* [VirialRemainder (2)–(3)](proofs/VirialRemainder.md) 对 AllExterior 所选的起始损失 $o(1)$ 序列，令 $B_y=1$。在充分小固定正孔下，非零自应力有 $B_x>.60m,\ \sum_P r_P>.35m$，$4m^2-3k^2=1$ 时改为 $5.20m,\ 4.95m$。高压正则点上若此下界失败，则任取一组充分小的固定横宽，逐边趋零的切向流在至少一个斜切线上有正的宏观集中。
* [ReachArea (1)](proofs/ReachArea.md) 对外法向接近格步的测力弧有 $\operatorname{tr}\Sigma_m(U_e(\tau))\le C_{\gamma,N}[M(\tau+d/m)+m^{-N}Y]$，$0\le\tau\le m^{-\gamma}$。[TiltedArea (2),(8)](proofs/TiltedArea.md) 用在六个切点。横距 $a$、图高 $H\le c a^2$、横长 $O(H/a)$ 内，两种斜截力上界为 $C_N[M(H^2/a+d/(ma))+m^{-N}Y]$，需 $maH\ge d$。起始横截线平均可用 $C_N[M(a^3+d/(ma))+m^{-N}Y]$，$ma^3/d\to\infty$。这里 $a\le m^{-\zeta}$，$\zeta>0$ 固定。
* [NarrowStress (1)–(2)](proofs/NarrowStress.md) 给 $d$ 有界时六个切点长段及偏心短段的法向截力。斜切点、$M\le C m^{-\nu}Y$、$0<\nu\le1/6$、$m^{-1/5+\zeta}\le a\le m^{-\zeta}$ 时，长 $O(a)$、高 $O(a^2)$ 的同心矩形有 $Z\le C m^{-\nu}a^3Y$。若 $a=m^{-\lambda},\ (1-\nu)/5<\lambda<1/5$，由 [ThinCore (1)–(2)](proofs/ThinCore.md)，可取内层矩形使除 $O(m^{-\eta}Y)$ 外任意切向流分解都给出贯穿路径，端点切向位移右减左非正，$\eta=\min(\nu,5\lambda+\nu-1)/2$。截断可用任意同一个取值在 $[-1,1]$ 的非减函数。
* [ClippedPorts (1)](proofs/ClippedPorts.md) 通过前缀流量差和横位移负部比较，在任意小荷载及频繁换排时仍能控制截断侧口。[OffsetCuts (1)](proofs/OffsetCuts.md) 对距斜切点横向 $O(\sqrt r)$、正高度 $O(r)$ 的各长度 $O(r)$ 横段给出 $C(m^\epsilon M r^2+LY/(m^2r^{7/2}))$ 的法向力界，$m^{-2/7}\le r\le m^{-\zeta}$。[ObliqueWork (1)–(3)](proofs/ObliqueWork.md) 由此把 VirialRemainder 的整链流下界推广到 FirstClean 起始选择上满足 $B_y\ge m^\nu,\ \nu>2/7$ 的真实平衡。若一份平衡违背整链流下界，这部分正则点连续损失除以 $n$ 至多为能量长度乘 $m^{2/7+o(1)}$。只计开窗内损失相对 $a_n$ 为 $o(1)$ 的部分。
* [ForcedFlow (1)–(3)](proofs/ForcedFlow.md) 取 $.165<r_{\rm win}<\kappa<\gamma<1/6$。每个适用网格除 $o(m^2)$ 个点数外，从开子窗的起始损失 $a_n$ 起有固定的 $z>0$。前 $z$ 单位的正则损失中，只要存在一份真实得分平衡不满足 $B_{\rm path}>.35m B_y$ 或 $B_x>.60m B_y$ 或 $B_y>m^{.165}$，合计至多 $O(m^{-(r_{\rm win}-.165)/2})$。若 $4m^2-3k^2=1$ 前两项下界系数可用 $4.95,5.20$。[OpenRows (1)](proofs/OpenRows.md) 仅在两端横移净增加的断接触排上测试两向偏序包络，[FlatCuts (1)](proofs/FlatCuts.md) 让截断在大块例外列上不变。仍允许全部下降由大流量正则点承担。
* [VerticalRelay](proofs/VerticalRelay.md) 在同一量词下，取任意固定的相对孔径容差，再取孔带充分靠零及 $z$ 充分小。每份高压平衡或真跳自应力，以上墙反力为一，任意竖力路径分解中都有固定正量贯穿上下墙的路径在四段斜切线附近遇到 $>1.01g$ 的整链横步增高，或有固定正量贯穿路径在去掉最大所计横步增高后仍有 $\ge.002g$ 的增高。允许在同排发生。由 [FlowTightness (4)](proofs/FlowTightness.md)，两翼 $|w|=D$ 的极限竖向投影质量为 $O(\sqrt D)$。[WallExcursion (1)](proofs/WallExcursion.md) 给出最短贯穿链上趋近水平墙的格点有 $-.006-o(1)\le v_{\rm in}\le1+o(1)$，允许短底排。
* [CornerRanks](proofs/CornerRanks.md) 在相同起始选择、损失差趋零时，证明任意非负自应力在 $h_e>1.01$ 的整链步上总竖力为 $o(B_y)$。取固定正的小 $z$，真跳处每份自应力的每种竖流分解都满足 VerticalRelay 第二项。此处 $z$ 及正量下界可随正孔紧带改变。
* [RankVariation (7)](proofs/RankVariation.md) 对同一初段的真实平衡给出多次增高或接触延拓障碍。任给固定 $C>0$，可取固定 $\rho,c,z>0$，使较小的 $z$ 单位中除 $o(1)$ 连续损失外，每份平衡按上墙力归一、每份竖力分解都满足该式。若没有多次增高，即使在距孔小于 $\rho$ 处任意指定总偏移至多 $Cm$ 的实位置，也无法把带权接触投影的总超额降至 $cg$ 以下。
* [BendingLoss 定理 1](proofs/BendingLoss.md) 在斜切口对 $q_e\ge m^{-.0001}$ 的接触作实际链配对。两端间每点都回到同一格排，切向误差全为 $O(g)$。除离孔至少 $c m^{-.232}$ 且切向总长 $O(m^{.233})$（物理单位）的例外段外，单链 $\sum b_e^2=O(m^{-1-.0003})$。因此连最靠孔的无完整标号区也只能产生 $o(g)$。用 [TallCuts](proofs/TallCuts.md) 的短截段估计、截断高度分部求和及 [幂次和序列检验](certificates/bending_loss.py)。
* [PairRelay 定理 1](proofs/PairRelay.md) 在 $4m^2-3k^2=1$ 与同一第一深窗起始段上，对任一自应力及任一竖力分解，至少 $c$ 的底顶路径在删去任意一步或同一条整链上任意两步后，其余整链及远翼横步增高合计仍至少 $10^{-4}g$。真实高压平衡允许另一种情形 $\mathcal R_{C,\rho}\ge c$。用 [ChainRanges 定理 2](proofs/ChainRanges.md) 的端点竖功界及 [计价检验](certificates/pair_relay.py)。
* [RowRelay 定理 1](proofs/RowRelay.md) 在 $0<c_0\le mg\le .51$ 的同一深窗起始段上成立。上墙力归一为一，每个非零非负自应力或真实高压平衡的任意竖力分解，须有固定正量的底顶路径在扣去一个排号的全部增高后仍有 $\ge10^{-6}g$ 的整链及远翼横步增高，或 $g\sum_P(r_P-W)_+\ge .0005$。$W=5$，在 $4m^2-3k^2=1$ 可用 $128$。两类平衡均不加孔边延拓条件。用 [RunClocks (5)](proofs/RunClocks.md) 的整段费用与 [整数检验](certificates/run_clocks.py)。
* [ScoreScales 定理 1](proofs/ScoreScales.md) 对任意内部开窗给出连续损失上界和跳幅检验 (6)–(8)。在一个或多个得分尺度上计算增高、体力和余投影费用，校正后超过 $\tau$ 的中心合计得分长度至多 $gh/(2\tau)$，二进平方和开方超过 $\tau$ 的至多 $80gh/\tau$。$h$ 是能量宽度。用 [HorizontalRemoval (4)](proofs/HorizontalRemoval.md) 的精确水平分流以及逆函数的二阶差分，不含折点数。第一深窗起始段的例外损失为 $O(m^{-(r_{\rm win}-.165)/2})$，其余正则中心对 RowRelay 的所有可用检验同时满足 (11)。[有理核对](certificates/score_scales.py)。
* [SupportBand 定理 1](proofs/SupportBand.md) 取 $J_m=[m^{r_0},m^{r_1}]$，$0<r_0<r_1<1/6$。同一网格上除 $O(m^{2-\delta})$ 个点数外，每一 $q\in J_m$ 都在第一深窗严格内部支撑真实全局闭值。所有支撑点的全部最优者及目标差 $o(1)$ 的竞争者在固定孔外都有完整标号和两翼预算。若 $r_0>.165$，[PrescribedLoad (1)–(5)](proofs/PrescribedLoad.md) 给出 $B_y\asymp q,\ B_{\rm path}\asymp mq$ 和缺口转向限制。见 [有理核验](certificates/support_band.py)。
* [TransverseCuts 定理 1](proofs/TransverseCuts.md) 在固定外部正向体力区用整个三角域测试非负实际平衡。每排只剩最小切向力乘以一个有符号的二阶差。支撑位置上总朝外荷载小于 $cL^2/m^2$ 的斜向截线半长 $L\le C(mq)^{1/3}$，水平满足 $L^3\le Cm(Lq+\sum_{\mathcal P_A}r_P)$，求和只取覆盖局部排的最短贯穿链。
* [DeepFaces 定理 1](proofs/DeepFaces.md) 在上述支撑点若全局值连续，右侧每条实际最优支都保持一条完整 $m$ 步贯穿链连同墙端。起点上全部行的实际平衡和右支保持行上的极限平衡都满足 (1)。有限斜率时每条这样的正最小流链要求 (3) 的 $c m^2$ 竖速度差平方和。无限斜率时每个承担首项损失的面中都要有运动点接入完整起点自应力图，不能只在六切点以外的孔边小面中开启。
* **仅固定部分站点。** [WindowPins 定理 1](proofs/WindowPins.md) 对 WindowSum (4) 的每个充分大的网格及带内全部点数，在同一方形固定 $n-Nd$ 个站点，$N\asymp m$，$4\log_2\log(2m)\le d\le c_1m$ 为任意奇数。其余点全域任意放置。条件全局值有唯一最优点集，在深窗严格内部宽 $\exp(-\Theta(2^d))$ 的小窗上保持 $O(1)$ 亏损，连续损失 $\Theta(n)$，无跳。首幂为 $2^{-d}$，按相对间距计的系数为 $\Theta(n)$。证明用多次两圆相交、整列容量和有缺位时的交替投影和，再用负型距离核比较所有竞争者。解除固定后该构型甚至允许局部增分。
* [MotionPaths (3)–(7)](proofs/MotionPaths.md) 将每个非零首项速度站点沿同时运动的接触路径接到正损失分量，并逐层走到墙。无穷斜率时，用起点系数和实际右压力可以各自作逐边的非负传递。第一深窗预定支撑点上若连续，中央六边形内紧集中的首项运动必须通过至少 $cm$ 个同时运动站点。
* [TangentStops (8)](proofs/TangentStops.md)、[CapBlocks (2)–(3)](proofs/CapBlocks.md) 在任一实际全局最优者上取至多 24 个可平移块，覆盖中央六边形内缩 $a^2$ 的部分，$ma^5/d\to\infty$。作用于长度不超过固定 $1+\eta$ 的一切跨块点对。由 [ExteriorOpening (2)–(4)](proofs/ExteriorOpening.md)，真跳等价于每个闭值最优者去掉这个区域后剩余部分都不能从原位置继续增距，且可达时最小最大位移保持原消失幂次。$d$ 有界可内缩 $m^{-2/5+\epsilon}$。
* [ExteriorOpening (6)–(9)](proofs/ExteriorOpening.md) 在 $d$ 有界、避开六个切点的紧弧、厚 $H$ 的固定小管，真实平衡的单边荷载、管内截线通量及所选跨块总荷载均至多 $CM(H+1/m)$，$M=m^2\max |f_i|$。允许任意外部反力，零体力时恰为零。正则连续损失中这些块的净得分功由相邻外部点的速度控制，尚未估计后者的总变差。
* [FixedRows 定理 1](proofs/FixedRows.md) 在 $C_*d/m\le b\le b_0$ 下覆盖中央六边形内缩 $b$ 的全部站点。仍有至多 24 块，近接触投影下界 $c b^2/d^2$。对任意闭值全局最优者检验右侧可达性时，$d$ 有界只须保留六边形外及边界内有界排。最窄选择的延拓常数是 $O(m^2)$，不声称和完整固定带同样小。
* [SideSlopes](proofs/SideSlopes.md) 和 [DoubleChords (2)、(7)](proofs/DoubleChords.md) 在 $C_*d/m\le b\le b_0$ 下将内缩 $b$ 区域的所有单边、定向截力和应力迹限制在 $C M(1+d^4/(m^2 b^3))$。这里 $M=m^2\max|f_i|$，不用上墙反力。还在严格正的几何扰动半径内同时给出任一短边的位移投影界，场的平均模比原上确界损失低。
* [JoinExterior (3)、(5)–(8)](proofs/JoinExterior.md) 将有限全局得分与正则连续损失交给外部决定。$d$ 有界、$b=m^{-2/3}$，过渡区给定位移 $R=O(1/m)$ 时，恢复所有点的附加物理损失除以 $mn$ 至多 $C mR$，允许重置过渡区。支撑位置增距 $\Delta E$ 至少要求外部最大位移 $c q\Delta E/m$（固定网格的右极限）。仍须检验外部的连续损失。
* [TipClusters (8)–(9)](proofs/TipClusters.md) 对预定支撑及第一深窗起始段除低阶量外的连续损失，强迫正量竖力路径出现多次增高，或在六个切点的任意固定邻域内有正荷载接触连成超过 $\lfloor(\log\log m)/(4\log 5)\rfloor$ 个非锚点的分量。非锚点到最近格的物理距离大于 $m^{-.05}$。后一项在删去总荷载小于 $cg/10$ 的任意接触后仍需存在，且须有投影检验 (1) 的正超额。
* [ChainAnchors (3)](proofs/ChainAnchors.md) 对每个贡献正值的分量，以 $R$ 表示物理直径加二（含关联锚），$q$ 表示以容差 $m^{-.05}$ 覆盖度数至少三的非锚点所需的任意旋转平移三角格数。有绝对 $A>1$ 使 $A^{q+1}\log(2R)\ge .05\log m$。当 $R m^{-.05}\le10^{-4}$ 时还必须关联至少三个不共线的参考锚。这里只用真实受力支撑。
* [WorkRoutes (3)–(7)](proofs/WorkRoutes.md) 在六口负功 $L_m\ge c>0$ 时，先删 $<cg/12$ 荷载及可选的自由边块，仍有至少 $cg/3$ 的实际接触有向路质量从 $e\le Cg$ 走到 $e>1/3$，每步按出发点误差在接触方向的正投影乘荷载收费。同一余图另有质量至少 $cg/3$ 的逐层嵌套缺陷，在 $[Cg,1/3]$ 每层均受净传入功和反向费用共同控制。对于门槛 $h\ge m^{-.09}$，反向位置允许距最近格点一。
* [TerminalEnergy (2)、(5)、(7)](proofs/TerminalEnergy.md) 在上述每个带质量的分量上，用接触荷载调和消元，得外锚对的非负系数 $K_{ab}$。实际压短量 $\sum K_{ab}(|p_b-p_a|^2-|X_b-X_a|^2-|v_b-v_a|^2)$ 至少为两倍所分质量。对直径适用的分量，还要求 $\sum K_{ab}|p_b-p_a|^2$ 严格大于原边权总和。大直径的修正可以用附加小边权，不能直接删去。
* [StripAnchors (1)、(5)–(6)](proofs/StripAnchors.md) 对三条连续晶格排上的锚，任意分叉的欧氏单位边上界延拓等价于没有跨外排紧路或两条外排紧路相连。最小删边权等于一族路径与连接边的最大装载量。若原图 $h=m^{-.05}$、不利方向的偏离不超过小常数乘 $m^{.115}$，每个这样的正质量分量要有步数至少 $m^{.05}/11$ 的受力基本路，最小边荷载对路求和至少为其质量。实际体力保留在 (6) 内。两路单边例全部锚对的最短路检验合格且内部平衡，却有严格正净功。
* [StripRank (3)、推论 2](proofs/StripRank.md) 真实闭值局部极大者的三排障碍必须在所选长路附近产生至少 $c/h$ 个带外点。外延可取任意固定 $\delta<(\sqrt3-1)/2$。当整个分量局限在该带时，必能接回。定理不要求度数二，也不要求体力为零。
* [RisingBlockers 定理 1、推论 2](proofs/RisingBlockers.md) 第一深窗中用 $1+10^3h^{2/3}$ 邻接合并非锚点，$h=m^{-.05}$。若此分量经过切点附近且实际接触外锚在三排上，则必有三排接回，内点任意宽。合并前若有障碍，对 $10^3h^{2/3}\le s\le .001$ 要有至少 $cs/h$ 条长至 $1+s$ 的跨分量非锚点对。裁去自由边后须用原分量判三排。对三排分量仍可能有带不利符号的深处体力。
* [WallMemory (3)–(8)](proofs/WallMemory.md) 对任意两个可行点集，未平衡力的对偶范数和带符号的接触松开量给出有限得分差上界。允许第二个点集跨过折点或真跳。宽 $h$ 的开窗内，某个右侧得分尺度上满足 (4) 的正则中心总共承担 $O_\theta(mNh/\ell(v))$ 归一化连续损失，尺度可以逐点选择。两份荷载都可用在后一构型上。
* [PressureDrift (1)、(4)、(10)–(12)](proofs/PressureDrift.md) 在 $n\asymp m^2$、物理直径 $O(m)$ 时，中心得分 Hessian 对任意位移的二次型均受该次得分凸性余量的常数倍控制。由中心处归一荷载导数得出有限得分差下界。在 FirstClean 严格子窗，除 $3m^{-\epsilon}$ 个正则得分单位外，任何保留中心受力行的右方目标均要求 $T\le 4m^{-r+\epsilon}(M+K/d)$。这里 $d$ 是得分差，$M$ 只需控制归一接触荷载的下降，$K=O(1)$。不保留时有松开量检验。
* [CappedCapacity (3)–(14)](proofs/CappedCapacity.md) 无分离条件的反向最大边长可对各旧接触分别收正部费用。所有费用系数取一给出精确硬约束值，任一边集的荷载和受两个坐标投影并长控制。正则中心附近凸函数精确恢复真实损失逆函数。宽 $h$ 的能量开窗内，在得分间隔 $d$ 上，扣除接触松开费用后的凸余量有加权积分上界 $M h d^2/2$，$M$ 为截断函数下降率。
* [ProjectedPaths (3)–(9)](proofs/ProjectedPaths.md) 以稍转的坐标轴消去每点一个变量。某诱导子图的贯穿路径转向泛函凸包在全维内部包含零，当且仅当有刚核。非整数物理边长时可按正路径张成逐轮删站点，任意边长可删路径，两法均给论文 II 的确切深度。
* [DeepProjection (2)–(11)](proofs/DeepProjection.md) 在第一深窗的起始段及指定压力支撑处，以上检验每轮都可只保留左右、左上、下右三类路径。有自应力且首轮每一整链都有一个可动横向坐标时，开启深度恰一。对真实高压正则点，三类路径到平衡的距离 $\Delta_X>0$，在 (5) 的对偶范数下，起始段有 $\int\Delta^*\,d\mu\le C m^{-1-r_{\rm win}}$。无跳时几乎全部该段损失都须发生在 $0<\Delta^*<g m^{-\zeta}$，可取任意固定 $\zeta<r_{\rm win}$。
* [DeepRepair (2)–(3)](proofs/DeepRepair.md) 在 $c_0\le mg\le.51$、$m^{-1/6}\le\epsilon\le\epsilon_0$ 时给出 $d_{\rm cl}(E)\le c\sqrt m\,\epsilon^{9/2}\Rightarrow D^+(E-5\cdot10^5\epsilon)\le C$。见证允许任意缺陷。若目标孔的斜向支撑值比源孔至少大 $12\epsilon$ 且两者足够近，源亏损可放宽到 $c\sqrt m\,\epsilon^3$。改变的是能量和容许的亏损，没有转移真跳。
* [FiniteProfile (6)](proofs/FiniteProfile.md) 使用固定大 $L$ 的有限门槛 $e_n=\sup\{E:D_n(E)\le L\}$，能量限于 $[1.28,1.31]$。任给 $\eta>0$，至少 $(1-\eta)|N_m|$ 个点数同时在 $C_\eta m^{-1/6}\le x\le x_\eta$ 有 $D_n(e_n+x)\ge c_\eta\sqrt m\,x^3$。全部点数在 $C m^{-1/9}\le x\le x_*$ 有 $9/2$ 次幂下界。均要求 $c_0\le mg\le.51$。
* [InversePopulations (1)](proofs/InversePopulations.md) 在固定正孔、容量取值有正长度的显式带上，另选至少 $c m^{17/9}$ 个点数有 $D_n^+(e_n+x)\le C\sqrt m\,x^2$。由 [PressureChords (3)](proofs/PressureChords.md) 和 [ResetBands (1)–(4)](proofs/ResetBands.md)，在 $C m^{-1/9}< E-e_n<\log^{-4}(2m)$ 若无真跳，则至少有 $(1/\log(7/2)-o(1))\log\log m$ 次连续下折。其全局最优者的墙力区间必须覆盖从 $C m^{3/2-1/9}$ 到 $c m^{3/2}\log^{-14}(2m)$ 的全部值。同一处的所有最优者都要能承担分给该处的压力。在抽象逐段凹的物理损失模型中，仅凭两幂次和曲率该计数首项不可提高。
* [ForceArea (2)–(4)](proofs/ForceArea.md) 按每对点的得分梯度补充辅助线段，完整力多边形总面积 $B_x B_y$，不在站点端射线上的面积至多 $(B_x+B_y)/2$。[FourFlows](proofs/FourFlows.md) 使质量至少 $1-C(1/B_x+1/B_y)$ 的实际两轴贯穿流可在同一批站点相交，路上不走辅助线段。无体力时无损失。
* [ExteriorArea (4)](proofs/ExteriorArea.md) 在充分小的固定正孔紧带、$d\le D_0$ 的正则部分 $G$，$|G|\le h$，给出 $\int_G D_n'\le C_\epsilon m^\epsilon(m^{5/32} h+\sqrt{(h/m)\int_G J_{\rm out}})$。$J_{\rm out}$ 只计固定孔邻域以外的站点上夹角正弦模至少 $1/2$ 的接触及墙反力乘积。允许任意实际非负平衡。因此在 $h=O(m^{-1/6})$ 的开窗中连续支付一个固定正量，必须有 $\int_G J_{\rm out}\gtrsim_\epsilon m^{7/6-2\epsilon}$。这里没有孔尖反力项，也未控制外部交会点上的强力。
* [WeightedBars (1)](proofs/WeightedBars.md) 对固定大小的等长杆系给出 $\lambda_e|\Delta u_e|^2\le C(\lambda_e\delta^2+\rho)$，$\delta$ 是指定端口坐标的偏差，$\rho$ 是其他坐标的平衡残差。由 [StrongPatch](proofs/StrongPatch.md)，端口误差 $O(g)$、残差 $O(g^2)$ 及竖向分力有界时，净功与横向整步路径加权扣宽只差 $O(g^2)$。若有 $g$ 级贡献，必有 $1/g$ 级的实际水平流量。
* [DyadicWork (3)–(4)](proofs/DyadicWork.md) 对固定点数、无限右斜率的右迹分支，设法向物理边长改变量为 $h$，主幂次为 $\beta=2^{-k}$。角变化阶 $p=2^j\beta$，$0\le j<k$ 的接触必须承担除以物理得分损失后的二次功 $2^{-j-1}+o(1)$，曲率份额为 $p/(1-\beta)+o(1)$。每个实际平衡均适用，包括真跳后的右迹。未作网格一致性的推断。
* [ReleaseLayers 定理 1](proofs/ReleaseLayers.md) 给出至少 $k$ 条不同的脱开约束。非整数边长时，若出现四次根或更高阶开启，最大非负自应力图的等式速度空间中必须有一组同时静止且自行跨四墙传力的站点。
* [NestedFaces 定理 1](proofs/NestedFaces.md) 与 [FaceDepth (1)–(2)](proofs/FaceDepth.md) 给出正方形上的平面深度界。任意物理边长 $\ell$ 时有限删除深度 $k=O((1+\ell)^{3/2})$，若全部接触至固定有限组方向的总角误差为 $O(\ell)$ 则 $k=O(1+\ell)$。后一界适用于深窗任一有界亏损的闭值、右迹全局最优者。见 [整数核验](certificates/face_depth.py)。
* [ReverseScore (2)、(6)](proofs/ReverseScore.md) 把闭值和右迹分别写成一组凸最小值的最大值。固定右支受力行在起点的任一第二实现都强迫真跳。(7) 量化由此得到的跳幅。
* [FrozenStress (4)–(5)](proofs/FrozenStress.md) 对固定 $n>4$，给定真实右支的正荷载模式，起点的分层线性系统第一次允许有限费用的层数恰为 $k$，二阶锥费用下确界恰为物理得分损失首项系数。式 (5) 适用于任意有限增距下的实现或带间隙的竞争者，不要求连续选择。
* 在非整数物理边长的正方形里，固定 $n$、右迹幂次 $\beta=2^{-k}$，$k\ge1$。[RightTiers (4)](proofs/RightTiers.md) 用右侧保持行控制每个发散幂次的荷载支持。[FaceWork (2)–(4)](proofs/FaceWork.md) 给出首项损失的逐面传递。[CrossedFaces (4)–(8)](proofs/CrossedFaces.md) 叠加全部起始行的正向删除图，两种非负乘子在每一面分配到完全相同的功。第 $i-1$ 层的每一个活动面都要脱开一条首项阶为 $2^{-i}$ 的不同约束。
* [JetBases (2)、(6)、(10)](proofs/JetBases.md) 只用论文 II 的原始输入，压缩后 $dn$ 维、每行一次，至多 $2\binom N{dn}$ 个二阶锥问题及有限代入即得局部系数。给出系数的代数次数界。$N$ 为接触和点墙关联总数，$k\le N-dn$。[ReverseJets (3)](proofs/ReverseJets.md) 独立得到反向凸问题本身的右迹幂次、费用下确界和对偶最大值。
* [JetRemainder (2)–(3)](proofs/JetRemainder.md) 固定点数、任意深度，扣除跳幅后的非恒定真实右迹为 $a h^\beta+b h^{2\beta}+o(h^{2\beta})$，$b$ 有限。以 $\beta=1/2$ 为例，$-F'_n(s+h)-a/(2\sqrt h)$ 有有限右极限。
* [SecondSelection (3)](proofs/SecondSelection.md) 和 [SecondBases (5)](proofs/SecondBases.md) 在所有平方根点给线性次项的有限凸计算。若只有有限个局部首项极小组，则在局部 $a\sqrt h+b h$ 后还有 $O(h^{3/2})$ 余项。更高层的次项计算有额外的严格方向条件。

## 同一间距的点数增量

只要求 $|m-\ell|+|\alpha k-\ell|=O(1/\ell)$，$t=1/\ell$，$a=\alpha n/\ell^2$ 在固定且充分接近一、不含一的内闭区间。取闭约束或严格右迹 $\diamond$，写 $D_n^\diamond=\mathcal B_n(\ell)-F_n^\diamond(t)$。若 $D_n^\diamond=O(n)$，有

$$
 D_{n+u}^\diamond-D_n^\diamond=o(\ell |u|)
           \qquad (|u|\to\infty,\ |u|=O(\ell)).
$$

有界整数 $u$ 的误差仅证为 $O(\ell |u|)$。对 $|u|\to\infty$ 且 $|u|=o(\ell)$，实际得分增量为
$$
 u\left(n\tau_a+\frac{n}{\ell}\frac{\alpha}{a}
                        (1+1/\sqrt3)(B_a+a B'_a)\right)+o(\ell |u|).
$$
其依据是[自由边平均点数修正为零](proofs/FreeMass.md)和[实变量表面项导数的辨认](proofs/BoundaryDerivative.md)。这些公式包含改变点数后的最优化。

若右迹亏损 $D_n^+=O(n)$，且 $h_n=F_n(t)-F_n(t+)$ 满足 $h_n/\ell\to\infty$，则同一 $t$ 上有一整段以 $n$ 为中心的连续整数，均有至少 $h_n/2$ 的真跳。该段半宽与 $h_n/\ell$ 之比还能趋于无穷。若每个充分大的 Pell 网格有一个 $h_n\ge cn$ 的这种起始点，将推出 $A(X)/\sqrt X\to\infty$。当前这只是[跨点数推论](proofs/Marginal.md)中的条件结论。

进一步，若只有 $D_n=O(n)$，对每个固定 $M>0$ 仍有
$$
 |\min(h_{n+u},Mn)-\min(h_n,Mn)|=o(\ell|u|)
                      \qquad (|u|\to\infty,\ |u|=O(\ell)).
$$
因此上段的 $h_n\ge c n$ 起始跳跃传递只需**跳前有界**，见 [Marginal 第 4 节](proofs/Marginal.md)。若单次真跳达到 $cnm^{1-\epsilon}$，一般相邻点数界已可直接给出 $\gg m^{2-\epsilon}/\log m$ 个点数发生真跳。

## 边中点相接

这部分另取 $s=t\sqrt{\alpha n}$，$a=s^2$，$z=\log s$，$f_n(s)=F_n(t)/n^2$。[MidpointTransition](../square/MidpointTransition.md) 给出唯一临界面积 $0.13929<a_*<0.13986$，$s_*=\sqrt{a_*}$，$z_*=\log s_*$。

1. [CornerConvexity](proofs/CornerConvexity.md) 给出 $0\le s^2\le a_*-C n^{-1/2}\log n$ 上 $f_n$ 的一致强凸性，排除真跳和向下折点。
2. [MidpointResponse](proofs/MidpointResponse.md) 证明连续极限 $f$ 在 $s_*$ 是 $C^2$，且 $f''(s)-f''(s_*)=-c\sqrt{a_*-s^2}+o(\sqrt{a_*-s^2})$ 在左侧成立，$c>0$。该侧各个解析分支的运动曲率趋于一个 Lipschitz 函数，差出的曲率必须在**斜率向上变化**中出现。在这里任一长度 $C n^{-1/2}\log n$ 的子区间，只要包含于 $[s_*-\eta,s_*-C n^{-1/2}\log n]$，就有两种不等价的全局最优者在某间距共存并向上换支。$\eta>0$ 固定，详见 [UpwardSwitches](proofs/UpwardSwitches.md)。
3. [NeckBudget](proofs/NeckBudget.md) 令 $A_n(z)$ 为两轴完整跨墙流除以 $n^2$。在 $I=[z_*,z_*+\delta]$，$\delta\to0,\ n^{1/4}\delta\to\infty$ 时，
   $$
      \sum_{z\in I} h_n(t)/n^2+\int_I A_n(z)\,dz
                  =(8v^2/(3A)+o(1))\delta^3 .
   $$
   这里 $v,A>0$ 是边中点超额势的参数和外法向导数，使用质量 $a$ 的未归一化连续最优测度。单次真跳至多为 $O(n^{3/2}\delta^2)$，故若过流承担的比例一致小于一，便有 $\gg\delta\sqrt n$ 个真跳。尚无该比例的严格上界。

## 整网及接近整网的点数

固定 $0<\epsilon<1$，$0<g=m-\alpha k\le m^{-\epsilon}$，$N=\lceil(2m+1)(k+1)/2\rceil$。[VacancyWindow](proofs/VacancyWindow.md) 证明在 $N-m^{1-\epsilon}\le n\le N$ 的整段整数上一致有
$$
 T_n=1/m+(E_*+o_\epsilon(1))g^2/(2m^2).
$$
当 $n=N$ 且 $mg$ 在正紧区间时，[FullEndpoint](proofs/FullEndpoint.md) 给 $2(m-1/T_N)/g^2\le E_*+O(m^{-1/5})$。在同一条件下，[FullTransfer](proofs/FullTransfer.md) 证明在 $1/m$ 为平方根下折，左邻 $0\le1/t-m\le C_1/m^2$ 无真跳。这些结论不需假设有宏观中央孔。

## 过体容量的得分和相邻点数

* [VacancyProfile](proofs/VacancyProfile.md) 给出 $mg\asymp1$、$0\le E_m\le1$ 的一致比较。整网 $N$ 删去 $p\le C m$ 个点，$F_{N-p}^\diamond-F_N^\diamond=-pD_m-\frac{\log(1+\sqrt2)}{2\pi}p^2+o(m^2)$，$D_m$ 是该文参考整网到中心的距离和。
* [ShrinkingExchange](proofs/ShrinkingExchange.md) 在两种错配符号均可用。令 $u=\ell^2/\alpha+(1+1/\sqrt3)\ell-n$，$u/\ell^{2/3}\to\infty,\ u=o(\ell^2)$。在该文有界亏损条件下，单步增删均给 $F_{n+1}^\diamond-F_n^\diamond=P_n+O(\ell^{2/3}+\sqrt u\log(2\ell/\sqrt u))$，$P_n$ 显式。最近点到方心的距离为 $(1+o(1))\sqrt{\alpha u/\pi}/\ell$。
* [ShrinkingTransfer](proofs/ShrinkingTransfer.md) 给出同一间距的跳幅累计比较，包括只有闭约束亏损界时的截断公式。对 $N=\ell^2/\alpha+(1+1/\sqrt3)\ell+O(1)$ 的端点，若完全等半径平台向下超过任意常数倍的 $\ell^{2/3}$，即能产生一段有大跳的点数。仅知端点渐近相等不能用此条件。

## 负错配下的直接删除

[Full47](proofs/Full47.md) 对 $(-1,4)$ 轨道原真跳给出无条件等式
$$
       k(F_n(t_4)-F_n(t_4+))\to 47c_1(2-\sqrt3)/16=.4310002838\ldots .
$$
[ThreeMinima](proofs/ThreeMinima.md) 给出匹配类少一点的相应量是 $(47Kc_1/32)(2W_4-W_0-W_8)+o(1)$，其中 $W_j$ 是同一段上的离散原函数减去斜率 $j$ 线性项后的最小值。由 [LostLeading](proofs/LostLeading.md)，该二阶差是 $O(\sqrt{\log k/k})$，与原跳幅之比趋于零。需要单空位匹配的部分在全平面单缺口性质下可推广至全局。

参数 47 的 $(-1,4)$ 轨道在 $t_4$ 满足 $F_{n-p}(t_4+k^{-d})>D_p(t_4)+.0021$，对所有充分大的 $j$ 和 $1\le p\le ck$ 一致，$d$ 是某固定正整数。单空位匹配类删一点后，闭值与右迹皆为
$$
       S(X)-C_X(q_0)+(47\sqrt3/128)\,4K(P_*+\Delta_\Phi)+o(1).
$$
这里 $K=1/(4z-1),\ z=(12+\sqrt3)/47$。若全平面单缺口性质成立，常数项推广到全局最优值。见 [SignedFour](proofs/SignedFour.md)。

[SignedVacancy](proofs/SignedVacancy.md) 证明参数 23 的双原子真跳与 26、44 的近端点真跳处，$1\le p\le ck$ 时 $n-p$ 点严格右迹超过原点数全部闭可行者直接删除 $p$ 点后的最高分，差分别大于 $.54,1.18,.18$。后两项原点数上界引用主线提交 a098b0e。尚不知道 $n-p$ 点自身的跳幅。见[有限核验](certificates/README.md)。

在参数 11 的双原子一级，直接删除的相应差大于 $.00037$。[OpeningBall](proofs/OpeningBall.md) 在 $|\mu-\mu_2|\le1/2$ 排除全部单空位匹配类的跳点。在参数 23 的四原子一级，[FourTransfer](proofs/FourTransfer.md) 在相同的有限间距 $t_4$ 得到
$$
     F^{\rm mat}_{n-1}(t_4)\ge D_1(t_4)>F^{\rm mat}_{n-1}(t_4+)+.18/k,
 \qquad
      \liminf k\big(F_n(t_4)-F_n(t_4+)\big)>.189 .
$$
两条单空位结果若分别换成全局无跳和全局跳幅 $>.18/k$，目前都以全平面单缺口性质为充分条件。关于原点数 $n$ 的改进不需要该性质。

[ExactFour](proofs/ExactFour.md) 进一步得到有限等式 $F^{\rm mat}_{n-1}(t_4)=D_1(t_4)$，且对闭值和右迹分别有
$$
  F^{\rm mat}_{n-1}(t_4^\diamond)
     =F_n(t_4^\diamond)-C_X(q_0)+o(k^{-1}).
$$
故 $k$ 倍跳幅趋于 $23c_1(2-\sqrt3)/16=.2109150325\ldots$，随后的一个 $\asymp k^{-7}$ 窗口内总损失为 $o(1/k)$。两种点数的闭最优者均可限制为四整峰构型（少一点时删 $q_0$）。此处对 $n-1$ 的限制仍然是单空位匹配类。

[平面单缺口的角度加权](proofs/VacancyAngles.md) 证明平方可和重排的非平凡反例必须有一点离最近格点超过 $3/8$ 个格距。[原单位边的限制](proofs/ShortBonds.md) 还表明，在原相位的任何最近格点指派都必须有重复标号，或有一对相邻标号的距离超过 $\sqrt3$。全平面问题仍未完全解决。

[平移相位定理](proofs/GenericPhase.md) 则对任何单缺口重排都给出无重号的最近格点编号，允许在编号前整体平移格子。重号点对数的相位平均严格小于一，因而有非空开集可以使用。逐面插值得到全平面保向同胚。

[移动未用标号](proofs/MoveHole.md) 消去了相位变化所带来的位移限制。只要有一个无平局、无重号的相位使每条原单位边的新长度都不超过 $\sqrt3$，重排便平凡。因此参数 11 的删点后无跳或参数 23 的四原子级删点后保跳若在无穷子列失败，相应平面反例在每个无平局、无重号相位都必须有相邻标号的距离严格大于 $\sqrt3$。

[六条径向射线](proofs/RadialBudget.md) 进一步给出定量的必要条件。在每个这样的相位，按不计重的原单位边求和，必有 $\sum_e(l_e-\sqrt3)^+>.04186$。这里 $l_e$ 是变形后的长度。

[六点环的两条路径](proofs/TwoArms.md) 用代价不增的重编号把下界提高到 $5/58=.08620689\ldots$，同时给出不依赖相位选择的点对必要条件 (11)。

[相位面积与单边超长](proofs/PhaseGap.md) 给出无重号且无平局的相位占比 $>.08$。若非平凡反例存在，占全部相位 $>.034$ 的一组可用相位中，每个相位至少有一条原单位边的实际长度超过 $\sqrt3+10^{-6}$。长边不必属于 Delaunay 剖分，排除这种情形仍是开放问题。

[自由六点环](proofs/FreeRing.md) 只假设去一个编号的外部三角剖分保向、尾部平方可和。即使对位移大小和边的转角都不加限制，只要原单位边都不超过 $\sqrt3$ 就有刚性。[长边配对](proofs/HingePair.md) 还排除了可用相位下仅有的一条长环边、仅有的一条通过空编号所在格线的长边，以及多条长边全在同一格线的情形。

[跨行排除](proofs/OneLine.md) 已处理唯一长边在任意其他格线的情形。每个可用相位都至少有两条长边，而且不能全在一条格线上。证明把角度估计同时用在六边形内外，十四种剖分只剩两个允许向长边所在行移近的扇形。

[展开环边与平行两边](proofs/Patches.md) 证明在每个可用相位，若恰有两条长边，则它们不平行。若还不共面，则两条都不能是环边。证明适用于不限位移和方向的外部编号，只需长面保留局部高度与长度条件。

[两条斜交长边](proofs/TwoLines.md) 完成所有双长边的排除。即使两条共用一个三角形，每个可用相位的非平凡单缺口反例都至少有三条长边。局部工具含 [Delaunay 角度罚项截断](proofs/Capped.md) 和[共面双长边的三面估计](proofs/Shared.md)。

## 参数 47 的有限价格

[有序最小值](proofs/OrderedPair.md) 把少一点匹配类的跳幅写成 $C_k\Gamma_k/k+O(k^{-2})$。其中 $\Gamma_k$ 可直接用两列有限价格的最小值得到。五个网格上的整数检验均给 $\Gamma_k=0$，不确定 $k^{-2}$ 级的得分差。[单点删除估计](proofs/KernelSums.md) 也适用于任意固定公因数的负错配轨道。

## 两个及以上空位

[TwoOpen](proofs/TwoOpen.md) 对任意固定负错配整网、任意有界参数 $\mu$ 且 $t=(1+\mu B/N)/\ell\le T_n$，给出真实的全局得分比较。对 $2\le p\le\epsilon n$ 一致有 $F_{n-p}(t+c(p+\log^2 k)/k^5)-D_p(t)\ge c(p+\log^2 k)$。任一能在原间距补回 $n$ 点的构型都不能达到 $F_{n-p}(t+)$。$p=1$ 的行为须单独处理。

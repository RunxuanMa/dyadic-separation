# 给主线的交叉核对说明

本目录位于独立分支 **research/bulk-jumps**，外部几何输入以提交 bbeec0a 为准。研究稿尚未端到端形式化。以下按主线最方便复用的顺序列出。

## 新增的固定正孔结果

[RankSplice](proofs/RankSplice.md) 是独立的有限三角格引理，能在保持全部三投影不等式时，用时间平均替换窄带中的切向投影。上下分别用一条每次不动或降一格的接缝。应用到真实急降窗时，应同时检查 [NoStraight §§2–4](proofs/NoStraight.md) 的原格余量、穿过正核的变差估计和同点数得分比较。不能直接套到没有能量退让控制的闭值极大者。所得 [NoReturn](proofs/NoReturn.md) 是第一深窗的路径回落结论，未使用第七宽度的表值，也不把结论用于负错配或特殊点数。

[TailFlux](proofs/TailFlux.md) 允许两类晶向压力在线上反复交换。对有序名次的最大有号超出量，沿这两类方向合计时交叉原子不提供净增量。还能消去内部极值的连续正来源，靠 [TailMotion (8)–(11)](proofs/TailMotion.md) 中对真实路径和反推纯斜路径的两次高度比较。全取时有一类斜号逆向的连续项仍须处理，未据此计任何新跳。


[RankTails](proofs/RankTails.md) 按物理格排的受力名次保留从右起任一末段。两个同向上行口均可指定份数，所有可容许的下口分配都给出比较。核心是三角格上两张平衡网的六个端口标签可分别按名次相加，力份数不变。


[OpenSide](proofs/OpenSide.md) 在一侧水平臂为空时保留另一侧全部实臂，证明上行超出量沿空侧传递。[SplitTurn](proofs/SplitTurn.md) 给出完整格上的精确接触和平衡，说明若只比较同一轴就会漏掉另一轴转来的超出量。这个局部反例不论证方形最优性。

[三轴格网重接](proofs/OuterTracks.md) 用整数斜力的左右次序写水平力，交换两相邻名次时在两侧杆均无力的区间做凹、凸延拓。能保留左右所有横杆，同时向外侧移两种上口任意一组。一个上口有时要由两个下口分摊。[实际平衡上的外侧比较](proofs/OuterTransfer.md) 表明两条上行臂的异常正部各由不相交的入口段支付。没有假定相交处力网只有少数几个转点。

[截臂后延](proofs/ArmExtension.md) 的关键是用远段读数作离散原函数，每隙横穿力一致小，所有隙上原函数横穿差的最大值之和有界。[两轴标记耦合](proofs/TwoAxis.md) 将其和有限重接结合，在任一对相反臂全零的内点去掉全部正增长费用。可用于交叉点任意稠密、错配常数不小的情形。

[三角格上的力网重接](proofs/TrackSwitch.md) 是独立的有限定理。若只有两轴有外臂，内部可有三向任意多次转点。任一批同分位进出口可以整体侧移到很远，保留其他端口。无需唯一应力，使用的是测试力网。


[长平弦](proofs/SideChords.md) 在弦外增加一个更远的同侧口，利用零增量格步上可自由选择的比例，校正加权平均号。允许用任一侧宏观投影作阈值。[内区功通量](proofs/AxisFlux.md) 沿可数条有压力的直线分解两种功的差，特别 (4) 给出从单个格位到正面积的偏差控制，后者只用格上分离及局部位移界。


[晶向平移](proofs/StarShift.md) 在交叉点附近保留一组平行压力的真实投影，另两组读单侧常规迹。[三向预算](proofs/StarBudget.md) 把每组的正负超出量增长归给同一笔宏观功原子，两种方向可同时收费。允许相交点稠密。该和式未跨最优者、未跨不同间距。


[截力原子定理](proofs/StarTrace.md) 适用于内区任意散度为零的非负三向应力。径向单调公式先给弱极限，再沿每一臂用窄条通量界找回原尺度直线上的全部质量。[受力点的投影](proofs/StarMarks.md) 还有单侧分布及一阶矩守恒，依赖真实格和小体力。


[滑动极值](proofs/RowFilters.md) 只用完整的局部三角格和实际非负平衡；(6) 以同向平移之和作测试，一次控制全部受力点本方向投影的局部振幅。[截口比较](proofs/FanTransfer.md) 可穿过多次转向的受力交叉区，合计两种斜向，不需要沿同一条臂延续。

[按荷载选排](proofs/LoadQuantiles.md) 和 [真实横移超过两侧迹部分的有向界](proofs/LocalChords.md) 是三晶向局部工具，不要求整翼和无原子。关键是在两表排之间，用两个同号斜向比较同时夹住所有未列排，再按实际横荷载选分位。可从局部截力、完整匹配、体力总模趋零及 $O(g)$ 位移出发。

[无原子截力定理](proofs/DiffuseWings.md) 已去掉下面两条结果的错配上限、移动开口限制和绝对连续性要求。若某一翼某条 $|t|<D$ 线上法向截力没有原子，则这条翼上不能有正量极限横功。两端横移迹在正横荷载开区间上还必须相同且为常数。保留得分体力趋零的情形。原子、斜向功、完整排仍要另证。

[横向阈值测试](proofs/ClippedMoment.md) 用单侧几何平均控制沿实际力路的阈值换号，总变差和横向误差同时有界。在 [WingSweep](proofs/WingSweep.md) 的横移条件及法向截力有密度时，任意固定错配都有中央开带横功为零。

[横排中任一列切开](proofs/RowMoment.md) 把该排的荷载与上下宏观横移之差联系到两边的功。[多排接力](proofs/WingRelay.md) 对任何多排合计，排除绝对连续截力和 $\lim mg\le\sqrt3/2$ 下的中央开带横功。截力有原子时还保留一笔代价。

[墙边斜路](proofs/WallRoutes.md) 给投影锥格场的精确换值判据，允许近墙折返、端点不在同列、奇数排间距。[单翼比较](proofs/WingDiamond.md) 用此处理固定正孔中央开带内的横功，目标能量有退让。

[首次越列](proofs/RecordRows.md) 只需夹层中存在两条有共同标号的近直链，可以有缺列、有回折。法向力路径按第一次越列记录，所得参考排号非减。即使没有夹层横向截力的局部小量界，仍可直接估计两端的高度差。用于 [斜切点超额力](proofs/SlantRecords.md) 得 $O(m^{2/3})$，不涉及特殊点数的真跳。

[任意点团的六方向前缀比较](proofs/BlockedDepth.md) 不需要孔或最优性。一个有限单位分离点团，将距离严格小于一的三角格位全部列出。按任一格法向排序，每个等长前缀的总纵深均不低于格位前缀，点团全长取等强迫全在格上。[ReachReset](proofs/ReachReset.md) 已应用到同间距、同一 $n$ 的真实替换。

[平直锚排的任意层堆积](proofs/RampPacking.md) 有独立的计算机辅助证明。含任意缺陷的周期半平面前方，相同点数下总纵深由先满后残的三角排精确极小化。[FreeRamp](proofs/FreeRamp.md) 进一步去掉锚，给出取等分类和定量的底排误差。可用于有限片的比较，但在弯曲孔边要另核对侧边和真实点数。

[第七参数处的三段最优场](proofs/SevenRecovery.md) 在一个指定正孔上给出高于一的首阶得分常数，依赖 [接表后的截断高度](proofs/CentralRoof.md)。可将 [PowerTables](proofs/PowerTables.md) 的极大平均筛选独立用于完整长排的表化。第二段的 [力恒等式](proofs/FrontBalance.md) 要保留未抽入表的整排重载。没有得到固定小点数的新断言。

**深窗的局部障碍。** [AtomicGap](proofs/AtomicGap.md) 说明普通高度的正量横边弯曲功需要邻近大斜力及 $c g$ 级横间隙。[LoadedGap](proofs/LoadedGap.md) 在平面给出精确的这种组合和负矩差，且外部固定时有与尺度无关的刚性界 (3)，允许添加体力 (6)。这不能直接移植为正方形最优者。使用尾段功时要保留斜向传力的远端信息。论文 VII 第一段的端值条件仍然有效，本例不具备那些条件。

**论文 II 可直接复核的进展。** [JetBases 定理 3](proofs/JetBases.md) 把原始系数问题压到 $dn$ 维、每条起点行只用一次，不要求给出右支。对每个 $dn$ 元基反向解两次凸问题再代回原约束。存在性证明在正向赢家中取最大范数，算法在反向最优面上取最小范数。第 5 节给 $a_X^{2^k}$ 的加权 Bézout 上界。[JetRemainder 定理 1](proofs/JetRemainder.md) 给全部深度的右迹二阶展开，不要求最优组非退化。最短复核是先看 JetBases (1)–(2)，再查 JetRemainder (4) 误差界及 (5)–(6) 的定量提升。实际正方形十二点的 16 个取等基和论文 II 高维例子见 jet_bases.py。所有结论都先固定起点和点数。

正方形内，单位分离、边长 $\ell$ 的任意构型，有限删除深度 $k=O((1+\ell)^{3/2})$。若靠近固定有限个方向的总角误差为 $O(\ell)$，包括固定孔有界亏损深窗，则 $k=O(1+\ell)$。只需核对 [NestedFaces §2](proofs/NestedFaces.md) 同一面内的倒推及 [FaceDepth (4)–(6)](proofs/FaceDepth.md) 的子面边长计数。与 $k\le n-1$ 取小。未断言任何深度能在正方形的全局最优支上实现。

针对固定正孔的第一深窗，[SupportBand (2)–(5)](proofs/SupportBand.md) 在一个点数集上同时选择所有 $m^{r_0}\le q\le m^{r_1}$ 的全局支撑点，$.165<r_0<r_1<1/6$。[PrescribedLoad](proofs/PrescribedLoad.md) 此时有指定压力的严格正真实平衡，$B_y\asymp q$，$B_{\rm path}\asymp mq$。支撑位置可相同，选点既可是真跳也可是连续下折。尚未分离两者。

[CrossedFaces (4)](proofs/CrossedFaces.md) 是对论文 II 速度公式的新应用。正向原始系数问题用凸上水平集的短射线得到非负乘子，再与右侧真实压力的层次叠图。两者在每个小面上分到的平方功一致，各活动面都须定阶脱开。这一版用非整数物理边长的正方形。第一深窗里，[DeepFaces](proofs/DeepFaces.md) 把连续支撑点的必要接触链升级为右支继续保持的整链。尚未得到新真跳。

[WindowPins](proofs/WindowPins.md) 说明论文 II 的多层幂在带固定站点的平面欧氏距离和问题中可以做到 $2^{-\Theta(\sqrt n)}$。选定固定点后，自由点可占固定正比例，并容许在整个正方形任意重选。原第一深窗中可定位一段双指数窄的纯连续 $\Theta(n)$ 损失。不能据此断言无固定点时也能实现，因为固定点可以缺少平衡。

[ExteriorOpening (3)](proofs/ExteriorOpening.md) 可用于正错配深窗的原问题。检验真跳时，对每一个闭值最优者，可先删去中央六边形距边至少 $m^{-2/5+\epsilon}$ 的站点（有界亏损），只判断剩余站点能否从原位置继续增距。增距路径的最小最大位移幂次不变。更强的有限几何结论是原最优者上存在至多 24 个可整块平移的部分，能把剩余部分的小位移直接延拓。对固定角度避开六切点的孔边带，厚 $O(1/m)$ 时实际单边力和截线力均 $O(1/m)$，不含总墙力尾项。依赖原全局最优者的自由边局部律，不能直接用于任意高分构型。

进一步由 [FixedRows (2)](proofs/FixedRows.md)，内缩量可取 $C_*d/m$。$d=O(1)$ 时只在六边形内侧留固定物理厚度即可，延拓位移的常数允许到 $O(m^2)$。

[JoinExterior](proofs/JoinExterior.md) 在 $d=O(1)$ 时将上述最大位移的放大从 $O(m^2)$ 降至 $O(m)$，内缩量仍可取有界个物理格距。允许在过渡区重置所给位移。若内缩量放宽为 $m^{-2/3}$，则过渡区给出的 $O(1/m)$ 位移有常数倍的平均费用，在实际得分压力中，[DoubleChords (7)](proofs/DoubleChords.md) 还将此内部的截力统一限制到 $O(1)$，全局墙力可任意大。两者使用同一平均截线，不要求内侧标号完整。

[ReverseJets 定理 1](proofs/ReverseJets.md) 给反向凸问题本身的系数公式，不预设它来自正向最优支。用于右侧正支持时是 FrozenStress (4) 的第二个证明。

[SecondSelection (3)](proofs/SecondSelection.md) 给平方根点的线性次项，允许多组甚至连续的首项赢家。需取下确界。[SecondBases (5)](proofs/SecondBases.md) 将这个下确界化成有限个凸问题和线性删除检验。新版 jet_bases.py 只从起点和取等行求出十二点所有 16 个得分次项，复现两个镜像赢家。

[ReverseScore](proofs/ReverseScore.md) 和 [FrozenStress](proofs/FrozenStress.md) 不需要孔。给定右支任意实际正受力模式 $G$，其在起点的第二个可行实现足以强迫真跳，且有跳幅下界。用同一个 $G$ 在起点解分层平衡 (2)，末层是自应力，上层允许在下一层正受力杆上另加任意二维向量流。最少层数即论文 II 的 $k$，费用 (3) 的下确界即物理损失系数。这个公式在 $k=1$ 时可达。最短复核为 FrozenStress §§2–4，尤其是用闭多面体像处理发散项，再按层次顺序增大分母。若取论文 II 的单位间距系数 $a$，$k\ge1$ 时这里 $A=a\,t_0^{2\beta-1}/n^2$。需要区别保持的受力模式和起点全部约束，后者在 [ReleaseLayers](proofs/ReleaseLayers.md) 中至少丢掉 $k$ 条行。

[DyadicWork](proofs/DyadicWork.md) 适用于论文 II 的任一固定点数真实右迹，扣除跳幅。若物理得分损失为 $A h^\beta+o(h^\beta)$，$\beta<1$，在当前点用同一支上 $zh$ 处的位置测试非负平衡，得到 $1-z^\beta-\beta(1-z)=\sum_p M_p(1-z^p)^2$。对角变化阶 $p=2^j\beta<1$，接触功比例 $M_p=2^{-j-1}$，曲率占比 $p/(1-\beta)$。两种推导分别见 §§2–4。(10) 还给出最高压力层的平方和归一。不能从该式直接推出大点数一致性。

[WeightedBars](proofs/WeightedBars.md) 不要求内部可补格，适用于固定大小缺陷。若端口偏移为 $O(g)$，内体力经归一化后 $O(g^2)$，竖向分力有界，[StrongPatch](proofs/StrongPatch.md) 把净功换成横向整步扣宽，误差 $O(g^2)$。可以只指定墙法向坐标。图内杆数须有固定上限。

[ForceArea](proofs/ForceArea.md) 和 [FourFlows](proofs/FourFlows.md) 可直接用于任意方形内的实际得分平衡。无体力时给出同一起点到四墙的单调路径耦合，完整保留各轴各接触的容量。带体力时假设 $n\asymp\ell^2$，归一流量只损失 $O(1/B_x+1/B_y)$。若有一向反力不大，误差可能没有用。孔外局部化另用 VerticalCone。

[PressureChords](proofs/PressureChords.md) 与网格、中央孔无关。在连续下折的同一间距，所有全局最优者的实际非负平衡都能实现左右斜率之间的**整个**反力区间。相减得到有符号平衡，负部由压力比控制。用物理得分减去线性边长费用选取内部支撑点，还能取全部接触、活跃墙严格正的平衡。主线 [FixedBlocks](https://github.com/RunxuanMa/dyadic-separation/blob/bd810de/papers/paths/FixedBlocks.md) 若需使用该结论，仍须在有限接触图和极限受力排之间另作比较。

[ThresholdMotion](proofs/ThresholdMotion.md) 和 [ManyGaps](proofs/ManyGaps.md) 使用一个随孔宽移动的真实分界，不能直接套在近满网。若有其他的变动中心和模估计，后者 §2 的第一次穿越计数不要求中心单调。主线至 dcd7653 的共同截口和饱和时受力排的有限性针对极限数据。要用 LocalPoles 还需要控制真实有限网格上偏离这些数据的运动。

[WeightedKorn §§3–4](proofs/WeightedKorn.md) 的离散速度估计只用空凸小孔之外的固定半径覆盖，也可去掉孔并直接用整个方形和固定的外权 $m$。在用于近满网前，要核对覆盖及 (10) 的点对总误差界。[LocalPoles §1](proofs/LocalPoles.md) 的复对数导数估计完全独立于这些几何条件。它限制低次局部模型在无例外区间可支付的连续损失，允许更换代数根或最优图。

[MirrorAngles](proofs/MirrorAngles.md) 的角度匹配及 [TwoPeriods](proofs/TwoPeriods.md) 的两墙距消元与孔及错配符号无关。两个接触连接同墙两点时，反射角速度互为相反数，故这一种墙面不支付独立方程。全局正则最优图的角度方程先去掉两条周期，仍至多只有两块可动。可直接用于检查有限图的实际转角。一个方程块内角数可能很大，不可直接把 [AngleBudget](proofs/AngleBudget.md) 中的 $q$ 取成二。

[ExplicitHole §§2–3](proofs/ExplicitHole.md) 把 WeightedSurface 的流函数截断在中央小方块外，转用 $f_a$ 本身，使 $\sqrt{(1-a)/\pi}\le .0013$ 有严格系数余量。该范围让第零轮就能使用 $E_c\in(1.2958203125,1.29600)$ 的最右解。数值系数见 [explicit_hole.py](certificates/explicit_hole.py)。

[RowSweep](proofs/RowSweep.md) 允许在两套有高度余量的有序实格排之间连续换排。临时波峰与两排相邻差同时正交，平移半个幅度处理非负性。[DeepPath](proofs/DeepPath.md) 再用四个小片作出同一批点跨越第一层的连续增距运动。该构造服从全部点距约束并有真实平方根损失，但只是候选路径。其提前失分说明仍需高分范围内的全局比较。

[ConeAverage (2)](proofs/ConeAverage.md) 可独立用于有限排数组。斜步控制 $V\pm W$，排的切向两端回到零，入锥与出锥的平均符号差为 $O(1/j)$。[SlipCost](proofs/SlipCost.md) 把这个不等式用于固定正孔。[SharpSlip](proofs/SharpSlip.md) 检查了保持整段单位接触时的平方根开启。若用于满网，必须重新检查端点，只有一端归零时系数不同。

[ConeRows (1)](proofs/ConeRows.md) 把 Pólya 罐条件化到任一末端区间，仍能按距离倒数支付横移和投影误差。它给半格错排上不需要竖向测试的内锥比较。用于靠墙网格时，须另查全部随机路径留在范围内或满足相应的镜像条件。

[RayBudget](proofs/RayBudget.md) 的截断后求和可用于不掌握异常线总费用的路径比较。[MovableRays §4](proofs/MovableRays.md) 在实际半格错排上保留隔行族，固定一端后，每条不合格的中央水平排只删去另一端一条线。[TurnPrice §3](proofs/TurnPrice.md) 的单排增量反函数次可加，故可在整数换支点同时抵扣误差。斜切点与水平切点的支撑差常数要求固定正孔，不宜随孔一起缩小。

[ReversePaths (3)](proofs/ReversePaths.md) 的墙功对偶和 [ReverseHeights (7)](proofs/ReverseHeights.md) 的无向路径消元均不需要格标号。若用于其他密度，须另给从墙功到正则损失的尺度估计。

最值得交叉核对的是 [WallThreshold](proofs/WallThreshold.md) 及其前身 [FirstUnit](proofs/FirstUnit.md)。在固定正孔、$c_0\le mg\le.51$ 时，包括充分大的正 Pell 网格，对整带除 $o(m^2)$ 个点数外的每个点数，若第一层所取开窗无跳，首单位归一化下降中 $1-o(1)$ 必须发生在 $B_y>m^{1/6-\eta}$ 时，$\eta>0$ 任意固定且小。可先核对 [ShiftWindow](proofs/ShiftWindow.md) 的固定偏移求和，再核对 [SmallCuts](proofs/SmallCuts.md)、[GapSquares](proofs/GapSquares.md) 和 [BrokenPorts](proofs/BrokenPorts.md)。前者提供接近 $7/6$ 的压力门槛，后三项使有界上墙力下的指数降至 $37/32$。尚不能推出有真跳的点数下界。

[TangentCuts](proofs/TangentCuts.md) 适合核对四个斜切点的受力。在距切点常数倍 $m^{-1/4}$ 内，有界亏损下的法向截力至多 $C(Mm^{-1/2}+Y m^{-5/4}\log(2m))$。以局部截力代替全域横向压力需用 $q<D$，此处不可令孔面积同时趋零。

[LevelWork §§2–4](proofs/LevelWork.md) 的排内高低值同时分离可以独立核对。对每个高度，向右、向左的两个投影表各取指定起点前的最小值和其后的最大值。测试的交并仍保留锥序，横差仍由原来两个投影的横差控制，不乘起点数。使用时须保证相反要求的格位在偏序下不冲突，并保留遇盘区域。

[MarkedWork §§2–3](proofs/MarkedWork.md) 提供了一个局部用法。只对横向接触完整的排把两投影换成同一高度，费用受横移平均值的总变差和格邻平方差控制。式 (6) 用一次有限最大最小运算就能在所有这些排精确恢复原高度，在其余排保留接触功符号。这样 [BrokenPorts (2)](proofs/BrokenPorts.md) 中的 $(UA)^{1/2}$ 可以删去，给出 $m^{1+\epsilon}$ 的上墙力系数。

[FaceLines](proofs/FaceLines.md) 对主线 GrowingStress §4 的极限多边形补充了有界亏损版本的有限约束。中央面的宏观非墙边内部每一步都恢复为同一参考格排的相继格步，即使中段碰自由边。对任一刚核，长度正比于 $m$ 的一段有这么多个互异接触方向全部进入宽 $O(m^{-2})$ 的角区。若用正荷载图而不假设刚性，仍有同一上界，但这时允许共线。

正错配 $g=m-\alpha k\asymp1/m$，$\sigma=m-1/t\asymp m^{-2}$。最适合核对刚核的是 [FacePressure](proofs/FacePressure.md)。在有界亏损的全局最优者上，任一非负自应力满足 $B_x\le C m\log^{3/4}(2m) B_y$，两个孔尖固定邻域内的逐横截线竖力至多 $C B_x/m^2$。这里用正荷载图中心面的空横弦。含体力时应改看 [VerticalCone](proofs/VerticalCone.md) 和 [PortPressure](proofs/PortPressure.md)。在 $d\le\ell^{\epsilon_*}$ 的整个范围内，[GrowingFace (10)](proofs/GrowingFace.md) 给每个非负自应力 $B_x\le C_\eta m^{1+\eta}d^3B_y$。同文 (1) 适用于一般平衡，需保留起始带平均竖力。

更强的增长亏损版本见 [PowerPressure](proofs/PowerPressure.md)。非负自应力的 $d^3$ 可换为 $d^2$，在真实得分梯度下有 $p\le C_\epsilon m^\epsilon(m d^2(1+B_y)+m^{4/3}d(1+B_y)^{1/3})$。适用范围限于固定正孔且 $d\le\ell^{\epsilon_*}$，不涵盖论文 VII 的 $\sigma=0$ 奇点或负错配。

第一层的同网格结果见 [RowRepair](proofs/RowRepair.md)、[PowerWindow](proofs/PowerWindow.md)。在 $c_0\le mg\le .51$ 时，能量 $E$ 可行且亏损不超过 $m^{1/1000}$，就能在 $E-C_1m^{-1/10}$ 处恢复有界亏损的严格可行网。左右翼保留实际整段，长短排的横向修补分别计费。得到覆盖整带点数的幂次窄窗，原点数不变，不能用作跨点数传递。

[ShiftWindow](proofs/ShiftWindow.md) 允许目标孔宽多出 $O(m^{-\gamma})$，只需补 $O(m^{1-2\gamma})$ 排，得到整带平均能量窗宽 $O(m^{-\gamma})$，$1/10<\gamma<1/6$。只比较固定点数偏移后的全局得分门槛，未转移真跳。[ShellPressure (9)](proofs/ShellPressure.md) 改进了真实连续损失的上界，但即使上墙力有界仍有指数差距。

固定小正孔下，第一层分界是 [SlitTables](proofs/SlitTables.md) 的双表容量。[NineBands](proofs/NineBands.md) 给出同批普通整数九个不交窗口，各有真跳或连续下折。[WindowSum](proofs/WindowSum.md) 与 [TipWork](proofs/TipWork.md) 给首窗无跳所需的压力集中条件。当前没有从九个窗口推出九次真跳，也没有建立本区的真跳密度。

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

## 五、负错配真跳附近删点时的新障碍

[SignedVacancy 定理 1](proofs/SignedVacancy.md) 已针对主线三个真跳给出严格比较，包括提交 a098b0e 的 26、44 两条。令 $D_p(t)$ 表示从任意原点数 $n$ 的闭可行构型删 $p$ 点所能取得的最高分。对每条轨道充分大的项，在原跳点 $t$，$1\le p\le c k$ 一致有

| 参数 $D$ | 原间距 | $F_{n-p}(t+)-D_p(t)$ 严格大于 |
|---|---|---:|
| 11 | TwoAtoms 双原子一级，见 [Eleven](proofs/Eleven.md) | $.00037$ |
| 23 | TwoAtoms 双原子一级 | $.54$ |
| 26 | NineOrbits 的 $t^0$ | $1.18$ |
| 44 | NineOrbits 的 $t^0$ | $.18$ |

构造允许在触及已删标号的正斜步上放入成反射对的负原子。其余步保持非负，面积平均的方差修正不变。44 甚至使用每层总质量 $-3$。这些结论排除了从整网闭最优者直接删点来见证同一真跳的办法。要判断新点数自身有无真跳，仍要比较不能补全的高分构型。见[代数与实网复核](certificates/README.md)。

另有[趋零孔的逐点交换](proofs/ShrinkingExchange.md)和[传递区间](proofs/ShrinkingTransfer.md)。两种错配符号均可用，但 $u=\ell^2/\alpha+(1+1/\sqrt3)\ell-n$ 需满足 $u/\ell^{2/3}\to\infty,\ u=o(\ell^2)$，且闭约束亏损 $O(n)$。在 $u\asymp\ell$ 误差为每步 $O(\ell^{2/3})$，不能用于本表原点数的常数跳幅。

### 参数 11 可以同时给出上界

在 [Eleven (1)](proofs/Eleven.md) 中，令 $q_0$ 为最近中心格点，$K=1/(2z-1)$，$R=S(X)-C_X(q_0)$。对删除一标号后的固定小匹配邻域，$N(\ell t-1)/B\to\mu_2$ 时，闭值和严格右迹均为
$$
 R+\frac{11\sqrt3}{128}K\big(2P_*+4(P_*+\Phi_c)\big)+o(1).
$$
这对趋向原跳点的任意微小参数变动成立。下界使用六个正原子和四个负原子，右开扰动使间距参数严格增加。上界在每个空位相位保留负质量前后的两次单独切口，以便计入弱极限中可能消失的抵消。若原处的 $n-1$ 点全局跳幅沿子列仍有正下界，则得全平面单缺口性质的反例。

### 有限点数判据

[OpeningBall 定理 1](proofs/OpeningBall.md) 进一步给出从任意给定匹配构型出发的右开运动。若目标测度有严格水平余量，负质量仅在已删边，且
$$
          \mu_*-m>\theta\|d_*-d\|_2^2 ,
$$
则经逐边修正，真实构型沿线段的参数可增加 $cu$ 而损分至多 $Cu$。参数 11 中每个中央空位匹配者都满足该判据，目标只需在四个缺口相位各放 $-5/3$。对 $|m-\mu_2|\le1/2$，其他空位的得分比严格构造至少低 $.06$。所以只要无穷多项删一点后仍在这一窗口有真跳，哪怕跳幅趋零，便得到全平面单缺口性质的反例。

## 六、四原子一级的无条件原跳幅改进与条件传递

参数 23，取 FourOrbits 第一行的 $t_4=a_4$。同一有限间距有
$$
\begin{split}
 \liminf k\big(F_n(t_4)-F_n(t_4+)\big)&>.189,\\
 D_1(t_4)-F^{\rm mat}_{n-1}(t_4+)&>.18/k .
\end{split}
$$
第一式及第二式都不要求全平面单缺口性质。第二式中的右迹限制为单空位匹配类，若附加该全平面性质则有 $F_{n-1}(t_4)-F_{n-1}(t_4+)>.18/k$。这是对上节双原子一级的必要区分。

* 主线只取第一式可直接用 [FourTransfer 引理 3](proofs/FourTransfer.md)。原点数严格高分者按 FourOrbits §2 已有四个峰，两对互为反射，所有间隔至少 $L$，至少一间隔等于 $L$（取极限）。两个代表距半整数的距离均在 $[L/2,1/2-3L/2]$。不可能同时在 $(.1149,.132)$ 内，那样每个间隔都严格大于 $L$。于是至少一对峰得 $.041c_1$ 的逐峰改进，另一对至少不损失。用原文中位点估计和 $c_1>.54$ 即得第一式。不需重做缺口证明。
* 少一点时，依次用 [FifteenWindows](proofs/FifteenWindows.md) 的抵消估计、[FourTangent](proofs/FourTangent.md) 的归一化缺口估计及 [FourTransfer](proofs/FourTransfer.md) 的得分比较。删除费用有 $o(1/k)$ 误差，普通逐点估计给出的 $O(1/k)$ 在这里不够。用到的方心权差已收紧到 $.00014<P_*+\Phi_c<.013$。

### 闭侧的精确补全和跳幅

[ExactFour 定理 5 及推论 6](proofs/ExactFour.md) 给出两个有限结论。对每个固定 $\varepsilon>0$，单空位匹配类里所有得分达到 $F^{\rm mat}_{n-1}(t_4+)+\varepsilon/k$ 的闭竞争者都可原地补回 $q_0$，恰有六条新接触。在 $t_4$ 的闭值有 $F^{\rm mat}_{n-1}=D_1$。在原点数上，**每一个全局闭最优者都是墙法向为零的四整峰**。后者无需全平面假设。其关键是使用 FourTangent (8) 的第一项，使误差 $\mathcal D$ 在有限格上恰为零，再用反射成对取整与距离和的凸性。

[ExactFour 定理 1](proofs/ExactFour.md) 用主线 [TwoLimits](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/papers/paths/TwoLimits.md) 的第二次诱导及本分支新的一维受限返回检验，得 $k$ 倍跳幅在少一点后的匹配类上也趋于 $23c_1(2-\sqrt3)/16$。推论 2 包括右边的 $k^{-7}$ 初始窗口，命题 4 给出闭值及右迹近优者的全部相位极限。这里没有使用少一点时相邻两峰之间只有有界格步误差的假设。附加全平面单缺口性质后，所有匹配类结论都是全局的。

## 七、平面单缺口的排除半径

[VacancyAngles 定理 1](proofs/VacancyAngles.md) 允许平方可和的无限尾部。单缺口非平凡重排必有点到最近格点的距离大于 $3/8$。先用 [VacancyRing §3](proofs/VacancyRing.md) 的扇形不等式，把代价压在十八条外射线上。对各顶点的六角和加权，三组平行格线的二阶差分恰好为这些射线补足长边费用。故两条相邻点数的全局归约都可以只考虑满足这些严格必要条件的反例。

[原单位边的限制](proofs/ShortBonds.md) 还表明，在原相位的任何最近格点指派都必须有重复标号，或有一对相邻标号的距离超过 $\sqrt3$。这一结论对整个最近格点六边形有效，六环点允许位移模至 $.578$。

[平移相位定理](proofs/GenericPhase.md) 则对任何单缺口重排都给出无重号的最近格点编号，允许在编号前整体平移格子。重号点对数的相位平均严格小于一，因而有非空开集可以使用。逐面插值得到全平面保向同胚。

[移动未用标号](proofs/MoveHole.md) 消去了相位变化所带来的位移限制。只要有一个无平局、无重号的相位使每条原单位边的新长度都不超过 $\sqrt3$，重排便平凡。因此参数 11 的删点后无跳或参数 23 的四原子级删点后保跳若在无穷子列失败，相应平面反例在每个无平局、无重号相位都必须有相邻标号的距离严格大于 $\sqrt3$。

[六条径向射线](proofs/RadialBudget.md) 进一步给出定量的必要条件。在每个这样的相位，按不计重的原单位边求和，必有 $\sum_e(l_e-\sqrt3)^+>.04186$。这里 $l_e$ 是变形后的长度。

[六点环的两条路径](proofs/TwoArms.md) 用代价不增的重编号把下界提高到 $5/58=.08620689\ldots$，同时给出不依赖相位选择的点对必要条件 (11)。

[相位面积与单边超长](proofs/PhaseGap.md) 给出无重号且无平局的相位占比 $>.08$。若非平凡反例存在，占全部相位 $>.034$ 的一组可用相位中，每个相位至少有一条原单位边的实际长度超过 $\sqrt3+10^{-6}$。长边不必属于 Delaunay 剖分，排除这种情形仍是开放问题。

## 八、参数 47 的负错配四峰级

[SignedFour](proofs/SignedFour.md) 对 $(-1,4)$ 轨道的 $t_4$ 证明 $F_{n-p}(t_4+k^{-d})>D_p(t_4)+.0021$，适用于 $1\le p\le ck$，其中 $d$ 是固定整数。单空位匹配类里，闭值与右迹有相同常数项，达到它的序列最终必须删去方心最近标号。是否有趋零的真跳待判定。此结论与参数 23 的 $t_4$ 传递不同。

主线可直接取用的两个工具见该文引理 3 和引理 4。

* 引理 3 允许在删点后用负的整步，检查两个相邻正步和两个短窗，再按 [ContactStrings](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/papers/paths/ContactStrings.md) 的办法解开接触。有限步可保留多项式右移量。
* 引理 4 是任意负原子数的方差上界。若 $0\le V=1+\rho((t,t+z])-zr\le M_*$，$\rho$ 总质量 $r$，负部支撑点至多 $h_-$ 个，则对 $U=l-\{lz\}r>0$ 有
$$
     \int V^2\le M_*+U-M_*U(1-h_-\{lz\})_+/l .
$$
这是由 $l$ 步和在去掉负原子后的下界对每一项先截断再积分。参数 47 用 $l=7$，将全部空位的 $r$ 上界由 $109.48$ 降至 $65$ 以下。

## 九、参数 47 的跳幅常数和少一点的首项公式

[Full47 定理 1](proofs/Full47.md) **无条件**给出 $(-1,4)$ 轨道
$$
       \lim k(F_n(t_4)-F_n(t_4+))
               =47 c_1(2-\sqrt3)/16=.4310002838\ldots .
$$
与 [TwoLimits](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/papers/paths/TwoLimits.md) 的 23 相同形式。这里不能直接套用 EvenReturns 的轨道假设。在 $t=c+\tau(R-\xi)$ 处，$c=(5z-1)/4,\tau=12z-7/2$，用 77 或 89 步平移得到相同的 $F$ 和 $\rho$，二次项系数为 $48\tau,(120-r)\tau$，$r=0,4$ 分别给闭值及右迹。先把 $\xi$ 限制到 $R\pm.002$，递推一次后即可使用 TwoLimits 第二个矩形及平局判别。

[SignedSimplex 定理 1](proofs/SignedSimplex.md) 恢复少一点时全部八个正位置，包括与四个负步同相位的情形。[SignedLinks 定理 1](proofs/SignedLinks.md) 对任意小的严格增距仍强迫一条有界的正步连接。[ThreeMinima 定理 1](proofs/ThreeMinima.md) 将匹配类跳幅化为一个一维最小值函数的二阶差。由此少一点后的跳幅除以原跳幅，上极限至多 $2-\sqrt3$。仍需全平面单缺口性质才有对应的全局推论。

## 十、改用一格水平平移

[UnitShift](proofs/UnitShift.md) 在互素异奇偶网格上用 $H=Z/2$，周期 $N/2=Mk$。使 $(i,l)=(m\bmod M,m\bmod k)$，则须对每个位置使用与 $i+l$ 同色的棋盘格作方向平均。这样核的差指标永远是偶类，沿一格的混合差仍消去重叠范围。重算墙切向的四个角项，在 $p_m=(P_m-\min P)/c_1=O(1)$ 处得
$$
     p_{m+H}-p_m=f((2m+1)/N)+f((2m+1)/N+z)+O(\sqrt{\log k/k}),
                   \qquad f(y)=\{y\}-1/2 .
$$
两步即回到 EvenReturns 的三项组合。另在 PhaseCodes (7)–(8) 中，把试探步数改为 $2z$ 的连分数分母，取与 $\sqrt{k/\log k}$ 同阶的正负两步，分母块的和为 $O(1)$，可把线性项上界改成 $O(\sqrt{\log k/k})$。

[LostLeading 定理 1](proofs/LostLeading.md) 由此独立复核第九节的原点数跳幅，余项 $O(\sqrt{\log k}/k^{3/2})$，并证明匹配类删一点后整个跳幅只有这一余项的上界。故第九节的比例上界可换成零。对无条件全局 $F_{n-1}$ 还需排除非匹配竞争者。

## 十一、移动空编号不再需要控制位移

[FreeRing](proofs/FreeRing.md) 的无长边排除不限位移和转角，包含允许平方可和尾部的外部编号。若重新编号以后原来的六边形限制丢失，仍可直接用。两点不等式的关键是把面积写成边的余弦、正弦及两个端点的径向位移，再用全部边投影亏损的总和限制单边。

[HingePair](proofs/HingePair.md) 的两面局部引理适用于超过 $\sqrt3$ 甚至接近退化的边。[OneLine](proofs/OneLine.md) 据此证明任何非平凡反例在每个无重号、无平局平移相位下都至少有两条长边，而且不全落在一条格线上。不要求这两条边在实际点集的 Delaunay 剖分中出现。这进一步约束参数 11、23、47 删一点后的全局障碍，尚未证明全平面性质。

## 十二、可用相位至少要有三条长边

[TwoLines 定理 1](proofs/TwoLines.md) 已经排除任意位置的恰好两条长边，包括共面的情形。在每个无重号无平局平移相位，都要有至少三对原相邻编号的距离超过 $\sqrt3$。任意外部编号也有同样结论，只需长边至多 $2.1$，且有且仅有一条长边的每个面满足长边上的高度条件。

可独立使用 [Capped (1)、(2)](proofs/Capped.md)。在外接半径至多一的面上，将 $2\arcsin(l/2)-\pi/3$ 截在 $\pi/3$ 后，$E\ge1.16\max|R_i|$ 一直有效。内对角权系数为 $-1$ 时，还能用余切补偿给出严格的双面下界。这个工具去掉了先控制环内面积的步骤，尤其适合半径可能趋近一的局部缺陷。

## 十三、参数 47 更小的跳幅怎样检验

[有序最小值](proofs/OrderedPair.md) 直接保留有限价格，第二项必须取 $p_{j-T}$。在 $0<u\le\delta_k/2$ 上分别求 $p_i+p_{j-T}$ 在 $i\le j$ 和 $i=j$ 的最小值。后者减前者为 $\Gamma_k$。少一点匹配类在原精确 $t_4$ 的跳幅为 $C_k\Gamma_k/k+O(k^{-2})$，$C_k\to4.76780178\ldots$。$j=3,\ldots,7$ 的五个有限格都已用整数证明 $\Gamma_k=0$，不代表已经验证这些格的无跳。

可单独引用 [KernelSums](proofs/KernelSums.md) 的双向指数和界。对任意固定公因数轨道、有界参数的整网，删去方心有界物理距离内指定一点，删除费用相对未变形格的误差是 $O(k^{-2})$。另见有序最小值第 3 节的有界步移动，可用来补偿将分裂峰收回中位数时的一阶导数误差。

## 十四、任意固定负错配轨道，删两点即可获得发散的严格优势

[TwoOpen 定理 1 和推论 2](proofs/TwoOpen.md) 适用于 CycleGrids 的全部固定轨道。在其有界参数处 $t=(1+\mu B/N)/\ell\le T_n$，有常数 $c,\epsilon>0$ 使
$$
 F_{n-p}\big(t+c L_p/k^5\big)-D_p(t)\ge c L_p,\qquad
              L_p=p+(\log k)^2,\quad 2\le p\le\epsilon n.
$$
$D_p$ 允许从任一闭可行者删除。故所有可补回 $n$ 点的方案都严格败给右迹。特别地 $N(\ell T_{n-2}-1)/B\gg(\log k)^2$。无须全平面性质。**不能从此推出少点后的无跳**。

证明把主线 [TwoVacancies 引理 1](../paths/TwoVacancies.md) 用在方心，使删两个相邻点就能释放一段长 $\asymp\log k$ 的横排。另一种情况直接取最佳中心删集内长 $\asymp\sqrt p$ 的排。令 $H=gq$ 为排半长，$q$ 为 $z$ 的收敛分母，沿排布置 $w_a=(H-|a|)^+$ 的负斜步。相邻横差只需估计两个分母块，可严格获得斜向伸长 $\gg B H^2/N$。另一部分位移沿正斜循环行进 $\lfloor6.964 k\rfloor$ 步再恢复，得分权差大于 $.0002$。第 8 节的整数积分也独立给出 $\Phi_c-\min\Phi>.000216163$。

## 负错配减少固定多个点时的新尺度

在 [CycleGrids](../paths/CycleGrids.md) 每一条固定轨道上，$p\ge2$ 固定时有
$$
    T_{n-p}-T_n\asymp \frac{\log^2 k}{k^5},
   \qquad F_{n-p}(t(\mu)+)-D_p(t(\mu))\asymp\log^2 k
                      \quad (|\mu|=O(1),\ t(\mu)\le T_n).
$$
两式均对全局真实问题成立。见 [TwoOpen](proofs/TwoOpen.md) 与 [LogUpper](proofs/LogUpper.md)。第二式右迹可换成闭值。少一点时仍有这两个上界，是否存在同阶下界要单独研究。

[ExteriorMax](proofs/ExteriorMax.md) 的关键是即使切去有界多个移动盘，沿正斜步 $P$ 的投影在长段上仍有定量单侧控制。用底墙先后命中两个给定相位弧，排除大峰。由三向投影将盘半径倍增时滞留的误差压到平方，短排缺边从邻排补估。建议与主线 ExponentialTails 一起检查。这里得到的是反射**有限**方形中，任意有界净缺口的指数尾加 $O(B(1+r))$ 误差。作为应用，达到 $S(X)-U_p-O(\log^2 k)$ 的每个闭可行者（也包括右迹极限）只在物理方心 $O(\log k)$ 内允许有匹配缺陷。

## 小型接触图与近格锚

[SmallClusters](proofs/SmallClusters.md) 不要求中央孔。若单位接触图中指定的一批锚距三角格至多 $m^{-\delta}$，$\delta>0$ 固定，把这些锚移回最近格后，可精确实现任一至多 $\lfloor(\log\log m)/(4\log5)\rfloor$ 个非锚点的分量的所有原单位边。非边可能重叠，所以用于反向位置检验。证明中的强制增长整系数四次多项式极小值间隔也可单独使用。

[TipClusters](proofs/TipClusters.md) 在固定正孔深窗把上述分量界用于实际平衡。仍未排除切点处大分量或实际路径多次增高，不据此推断真跳。

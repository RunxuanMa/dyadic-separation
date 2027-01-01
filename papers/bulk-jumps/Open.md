# 未解决的问题

## 全局真跳

暂停时的未核验方案见 [BlockRows](drafts/BlockRows.md)。能否只抽查固定数目的完整长排，且保留真实方向误差和各墙的界？即使这一步成立，仍须控制其余费用 $P_0$ 与整块同时开隙。

[FastLong (4)–(7)](proofs/FastLong.md) 需处理长排横步在 $O_\gamma(1/m)$ 总间隙下承担连续下降的可能性，及其余行的贡献。若只抽查最便宜的少数几排，能否使所需的相对速度再增大？

[NoLongCost (6)](proofs/NoLongCost.md) 已可不计长排横向开隙。[TrimRows (6)](proofs/TrimRows.md) 又去掉任意指定的正比例小批短排，尚须分析分散在正比例短排上的开隙，及斜边与墙隙是否足以承担余下的损失。

[LogOpenings (3)](proofs/LogOpenings.md) 右侧能否得到 $o(\log n)$ 的独立估计？[SparseOpenings (2)](proofs/SparseOpenings.md) 给当前间隙代价小的正平衡，仍须研究真实接触支能否把亏损从 $O(1)$ 推到 $m^{b_*}$。同一组行只张开一次的标量例子也能通过对数积分检验，限制反复开合次数本身不够。

[OpeningRates (6)](proofs/OpeningRates.md) 去掉了水平速度项。能否证明正向开隙在九窗内不能反复承担正量损失？长度微小不保证正变差微小。[FillStress (4)](proofs/FillStress.md) 中的有号式可比较任意两个构型，但跨支时既有角度余量又有未接触点对，需另证累加上界。


[ProbeWork](proofs/ProbeWork.md) 的两笔费用能否同时压低？原接触图不收开隙费，但极平的横接触可能使余切很大。改用正步长可以压下余切，须为墙隙和非接触的阻挡点对付费。应特别检查是否可用局部距离的单侧变化吸收水平越界速度。


如何独立压低 [TwoSidedNorm (1)](proofs/TwoSidedNorm.md) 的正则上墙积分，使 $N$ 倍的量严格小于无跳条件的下界？对跳处也成立的同阶比较不够，需要专门对正则最优运动的约束。


[TipEntry](proofs/TipEntry.md) 已排除精确第七宽度、大反力时水平孔尖高度的墙力原子。[WholeWall](proofs/WholeWall.md) 允许第一重极限后令 $R\to R_7$ 且 $G$ 任意大，但在大反力下还有系数二。即使得到全墙比值一，[NormWork (7)](proofs/NormWork.md) 仍有真实的 $N$ 倍换算。下一步要控制在相对得分上能连续走过多长，或找到正则平衡和起跳自应力可分离的量。[SeventhTips](proofs/SeventhTips.md) 已解决 [PhaseTargets §4](proofs/PhaseTargets.md) 使用小斜功时的大反力下界问题，暂未解决斜切点所需的更高门槛。


[HeightTangents](proofs/HeightTangents.md) 的面积恒等式怎样限制 [SlowTrace](proofs/SlowTrace.md) 的实际力路？沿一个晶向不变的坡仍可在竖线上读出正增量，且脊线可以是面积零测集。优先从真实横移的相位差、斜接触的受力方向、整链或余力的传递求额外限制。还要区分系数二的改进与 [NineBudget](proofs/NineBudget.md) 的真实积分缺口。

[HalfReaction](proofs/HalfReaction.md) 消去了内层较外段多出的反力指数，仍差 $7/18$。需要不通过 $m B_r A_r Z_r$、$\sqrt m B_r^{3/2}Z_r$ 的外部转步和穿盘估计，或直接限制正则段承受的连续损失。前者若只用共同静力公式，将仍受 LayerStress 的限制。


更新至 [SmoothedSections](proofs/SmoothedSections.md)。消去两口正量回落的反力幂次与九窗连续段的预算临界仍相差 $101/225$。外层盘中路径及干净角度的费用能否在法向上按真实传力而非坏盘最大半径计？即使两口回落已消失，尚须限制多高度并存的整链和非整链的分工。[AccordionSwap](proofs/AccordionSwap.md) 排除的同相小折叠是否有允许相位改变、不需两侧余量的推广？


[InnerSections](proofs/InnerSections.md) 将无回落门槛改为任意固定 $\nu>3/5$，仍高于九窗可强迫的反力。[RowSlices](proofs/RowSlices.md) 对同一网格的长排另有振幅要求。能否在仅用很短的横步时，通过大量同向小步覆盖宽区间，同时在很少的列上积累大部分功？必须检查真实斜接触怎样供给这些横步。

[TangentDrop](proofs/TangentDrop.md) 和 [NoReturn](proofs/NoReturn.md) 给出第一深窗的回落排除范围。能否用移动的小方块和实际法向高度的分层，替代固定框中 $W M=o(1)$ 的要求？若中央两切位都能消去，在 $D<d\le R$ 还要处理同一路从两个切点转向的可能性。另一方面 [ThroughLevels](proofs/ThroughLevels.md) 已知只用高度密度不能排除无界种高度。需要将一条整链的受力高度与所有其他排的横向位置联立，再接回 [NineBudget (9)](proofs/NineBudget.md)。

[TailFlux](proofs/TailFlux.md) 已将 [RankTails](proofs/RankTails.md) 的有号末段比较接上连续部分。余项在 $X^*=K$ 且 $D>0$ 或 $Y^*=-K$ 且 $D<0$，还必须 $-m_+D>\sqrt{p/(2q)}$。先研究这种端点费能否在真实接触中实现，以及两种方向的正源能否接续。其次把转墙和完整带的输入接进 (1)。仍然不能把有号末段的最大值与全部正部等同。


[同侧比较](proofs/OpenSide.md) 的 (1) 能否去掉水平臂费用，或只付可在同一平衡的其他方向中抵消的部分？(2) 不能直接去掉，见 [SplitTurn](proofs/SplitTurn.md)。需要允许转轴、一次动到两个入口，不能只配同名次。

[OuterTransfer (1)](proofs/OuterTransfer.md) 已在三轴点得到两条上行臂的**外侧**正部比较。但沿同一轴延续到下一交叉点时，可能要付另一侧的正部。尝试统一向同一物理侧重接两种出口，或把换侧与沿线功一起计入。不要把 (2) 的两个入口最小值直接换成最大值。

[TwoAxis (3)](proofs/TwoAxis.md) 已处理缺任一轴的内点。真正剩下的三轴点包括只有三根朝外臂的平衡三叉。能否沿任意两种上行方向把正超出量相加后作传递？必须允许入口和出口每个方向的总力不同。单个方向的结论不能直接用于三叉。

若三轴都有外臂，[TrackSwitch](proofs/TrackSwitch.md) 的矩形交错表多出外部横杆。能否保留全部横口，再抽离某批竖向名次，或同时处理两种上行投影？


[AxisFlux (1)–(3)](proofs/AxisFlux.md) 将内区的宏观功与真实功差写成带方向的直线通量。结合 [SideChords (1)–(2)](proofs/SideChords.md)，各端点的正部可以沿本轴向前传播。能否排除由三方向相互输入、线段中间增长、再有部分在交叉点损失的封闭传力？需要连同触墙反射、可能稠密的交叉点和孔边通量一起分析。


[StarBudget (3)](proofs/StarBudget.md) 已能合计内区三向全部原子来源。能否从同一构型的真实功 $\mathcal P$ 减去 $\mathcal M$ 的非原子部分之后，控制剩余的 $\mathcal M_{\rm atom}$？还需核对壁上原子、两端完整带的通量和孔切点。不要把 $\mathcal P$ 无原子用成 $\mathcal M$ 无原子。


[StarMarks (3)](proofs/StarMarks.md) 的一阶矩允许某条上行臂的高投影同另一条上行臂的低投影抵消。能否保留真实标记，用平移比较把上行两组的正超出量之和控制在下行两组的对应量以内？


能否将 [FanTransfer (2)](proofs/FanTransfer.md) 的正尖峰从交叉区一路推至完整排？只逐次相加仍有 $O(gm)$ 的误差。滑动极值可以读到个别未加载格线上的低谷，不可直接用 [LocalChords](proofs/LocalChords.md) 的两侧宏观值替代。

[LocalChords (9)](proofs/LocalChords.md) 在原子处仍读实际进出力路。能否把 (11) 改为沿另外两晶向传来的异常投影？[LoadedGap](proofs/LoadedGap.md) 表明单点不能无条件删项。需要同时考虑相交的平行束以及每条线的远端。

[ChordBalance (15)](proofs/ChordBalance.md) 已完成无原子的部分。若法向力有原子，选排横移的左右值和实际力路读数可能三者不同。能否直接在原子两侧比较 [DiffuseWings (4)](proofs/DiffuseWings.md) 的矩？另查斜向线段和两条水平孔尖线。

[UnequalCuts (5)–(6)](proofs/UnequalCuts.md) 能否进一步利用截力的单侧符号，在原子正中横移空间跳点时消去循环移位的误差？

[WingSweep (1)](proofs/WingSweep.md) 是否必须出现有正荷载的移动开口？能否用三角格的实际转向，在宏观竖力含奇异测度或横移有移动跳点时推广 [ClippedMoment (11)](proofs/ClippedMoment.md)？若只对一条有限带假设整体秩，开口能否全扫过这段横距？

[WingRelay (8)](proofs/WingRelay.md) 可否用比值 $\beta$ 之外的有向比较？把横移超过两侧迹的实际排成组，用这些排中向上的真实路径同时计功。难点在横移符号来回切换，尤其是没走横步的斜向力路。

[TwoTails (2)](proofs/TwoTails.md) 允许截力原子，也允许每条线有向两边无限延伸的正功列。如何将不同排上的竖力及位移联系起来，排除这种接力？

[WingDiamond (3)](proofs/WingDiamond.md) 的沿途投影损失能否在所有候选近墙口对上与反序量比较？尤其当反序量本身趋零时，单靠有限表的未用高度可能没有固定收益。可尝试只改同一翼的一段时间，或同时用靠墙端点两侧的顺序。

[SlantRecords](proofs/SlantRecords.md) 中 $M m^{2/3}$ 在固定端点选择、收缩框截力、翼上遇盘口及整层合计等处同时出现。能否把孔边可达集按真实面积计费，并在翼上用排的局部高度和取代逐排最大值？[RecordRows](proofs/RecordRows.md) 的首次越列能否直接用于孔尖非平行的两条链？

能否用全局得分比较排除 [WingTraces (2)](proofs/WingTraces.md) 的横移费用？工作区只要到 $x=1/2-R-|t|$。从近墙出发的两条投影线相交在墙外时，要保留折返的损失。尚需处理向斜切点和水平孔尖收缩的区域。

[StrainPower](proofs/StrainPower.md) 中正量功需要切向跳差或边界读数不符。集中力路径上如何支付二者？单靠强 $L^1$ 收敛无法将位移直接代入真实口力。

[CentralCut](proofs/CentralCut.md) 对任意中央收缩带给出实际竖力的功空缺。能否用相邻两口的真实投影读数取代 (9)–(10) 的一？需要处理无横步路径的原子、转向时两侧横移不同以及靠近斜切点时的标号。向各高度加总不能重复支取同一单位竖力。

[SlantPairs](proofs/SlantPairs.md) 已配对两口，但 $3/4$ 仍高于连续损失所需。需同时收紧入射宽度、带内换排、侧移截力和完整夹层截断费用。内框截力与固定外框截力相差幂次，不能直接代换。即使消去超额高度，接近一的墙力比仍未处理。

[MatchedSteps](proofs/MatchedSteps.md) 中的台阶可接，但所选块与切点仍隔 $\asymp m/D$。能否在只有稀疏接缝失效的情况下将 (5) 推到压力集？要处理相反方向同时来力的切向完整排。

[ArcPower](proofs/ArcPower.md) 的幂次节省能否使压力落在剩下的稀疏例外点时仍有矛盾？需区分按弧长计的密度与逐接触的荷载。

[ArcOrder](proofs/ArcOrder.md) 的 $o(m)$ 能否在所有六个切点的接触集上平均到真实荷载？可能有零密度的离格点，仍传递正量功。

[TiltTransport](proofs/TiltTransport.md) 已去掉角度乘直径。接下来的费用在接回未动点时产生，能否只按实际短缺的格边付费？能否通过从孔边截断向纵深方向传播的位移，避免把同一接缝误差付给整片？

[ReachReset](proofs/ReachReset.md) 的长路如何与 [WorkRoutes](proofs/WorkRoutes.md) 的传力路径合并？一个阻挡点可能只阻挡候选补位，在原构型中的荷载为零。能否对离格的真实总位移而非点数收取接缝代价？

[CapReset](proofs/CapReset.md) 的外圈是否能在有压力的孔边自动找到？需将宏观完整性传至受力处，或允许有缺口的斜边。

[TwoSlantReset](proofs/TwoSlantReset.md) 仍须在实际高压斜切点处理父步缺失、同排横距和自由边重排。[RampPacking](proofs/RampPacking.md) 已完成整锚排任意深度的证书。[FreeRamp](proofs/FreeRamp.md) 甚至不需要锚。接下来须在有限孔边控制斜接缝、非恒定经验势及点数。三十度旋转的格排仍排除单道双侧三角权的一般结论。

[FrontLevels](proofs/FrontLevels.md) 中的中间高度若由多条不同重排接力，能否追踪真实通路？单排存在无界多次往返时，有限个倒数之和的无理性判别不再直接适用。

[NormalWork](proofs/NormalWork.md) 的 (5)、(7) 把超出单向折块费用的平方功转到反向供力和长路径。在破坏内部功界的实际接触图上，需要把这些量与位移场、重新定位和全局最优性相连。

[BentPatches](proofs/BentPatches.md) 排除了同段双侧孔边图案的刚性移植。[WindowClipping](proofs/WindowClipping.md) 已能按大孔的轮廓重新剪裁且满足全部跨缝分离，但须真实接回，特别是穿越斜切线的传力路。还需研究 $L\lesssim\sqrt m$ 的离散排。

[RayLoss (2)](proofs/RayLoss.md) 给出过斜切点改低的必需法向平方功。真实体力与轻载微弯仍可共存。即使把远墙比完全限制在一至二之间，也须处理此区间内的蓝色高压。跨网移植应先在受方同一间距、相同点数下核对所有接缝。

[NormWork (5)](proofs/NormWork.md) 中过大的远侧墙力需要实际竖力沿斜切线传至孔的斜切点。高段向内走到斜切点另一侧时，真实接触路可否经一片自由边换回低位？须保留格向角和切点处的缺陷，二维应力对点无原子不能直接排除截面原子。另需处理低于 (5) 门槛的大反力。多窗反力积分小还不足以压低连续得分积分。

[StrictTables](proofs/StrictTables.md) 证明整表严格性，尚未解决指定首列对容量的影响。无法直接把结论用作两表严格性。[StableRoof](proofs/StableRoof.md) 已将接表后高度传到固定邻域，未定量处理临界开窗中可能持续增长的位移或新缺陷。

[SevenRecovery](proofs/SevenRecovery.md) 在 $R\to R_7$ 给出首阶得分的下界及一侧恢复。需要把结论传到每个点数可用的固定邻域。不能假定具有 $mg$ 固定正上下界的网格可逐个点数落入宽 $o(m^{-2\gamma})$ 的孔带。即使外部极限唯一，临界附近仍可能付出新的缺陷费用。

[NineGrids (2)](proofs/NineGrids.md) 使任意三个同范数列中的网格有一个残差。需从三种独立的真实最优者获得新约束。仅把接触链数量配平不能说明接触图兼容。

[OrderedPower (1)](proofs/OrderedPower.md) 是数值配给。WorkRoutes 提供带内的实际路径，但尚不能证明同一单位力能跨过多个相邻障碍并按同一方向作功。

[ChainComparison (5)](proofs/ChainComparison.md) 的下界只对含高度的空间积分。即使在整段成立，现有指数也仍容许它小于能量窗宽。还缺贯穿链之间的真实接触平衡对独立弯折的限制。

[SideSag (7)](proofs/SideSag.md) 排除了只有中央折起而两侧水平的模型。需要比较一批真正相容的斜步及横接触，或构造保留其余得分而能回收 (3) 的全局可行方案。SameTransfer 目前的 $o(1)$ 误差不能直接与该量比较。

[SlantSwap](proofs/SlantSwap.md) 尚未排除横移跳点原子和墙原子，也需对大 $mg$ 排除二尾差承担弯曲功。整格换序要求途中所有被平移的顶点具有同排相同的极限横移，不能直接用在跳点。

**更新**　[RowLevels](proofs/RowLevels.md) 已去掉大错配的二尾差项，仍需控制原子在 (9) 两个方向上的不利跳变。

[SeventhForce (1)](proofs/SeventhForce.md) 排除 $B_y\gg 1+B_x/m$ 的无界比值，仍允许 $B_y$ 与 $B_x/m$ 同阶大或孔尖主导。需将列缝高度的饱和传给实际受力取样，及研究能否在 $1.29$ 窗取得类似结论。

[OuterShare (4)](proofs/OuterShare.md) 已要求远离孔尖有正量的功。尚需知道这笔功能否落在精确排高表的移动前沿，是否必须使用一批特定长排。

[TwoFronts](proofs/TwoFronts.md) 中早期七步位置可变，两条界线在其后的微观传力未知。还需要把非饱和价格下的共同零列限制移到 $1.29$ 的实际平衡。

[ShallowPower](proofs/ShallowPower.md) 在第一深窗排除了更高的供功层。仍需处理低于 $O(m^{.700})$ 的薄带和大上墙力。缩窄横向时要重新检查 $H_*^2\lesssim U\sigma$。

[FallingCut](proofs/FallingCut.md) 是有限步比较。跨界平方余量与步长平方同阶，不能把原构型到目标的直线插值当作全程可行。需继续检验重铺比较能减少多少带权几何费用。

[LowPower](proofs/LowPower.md) 与 ShallowPower 的高度间隔为 $.525$ 至 $.700$。重铺时直接在两侧清空一列要付 $R^2/m$，在斜侧界下移 $s$ 可降至 $s R^2/m$，但需要侧界横移误差小于 $s^2$。继续研究中间层的传功，尤其是横、斜线遇稀疏缺陷的情形。

上述间隔已由 [MiddlePower](proofs/MiddlePower.md) 补上。剩余的全整数高压层需要 $B_y>m^{\nu-.110}$。争取先将 $m^{1.110}Y$ 改为 $m^{1+\epsilon}Y$，再把 TipBalance、AllWings、EmptyColumns 接入每个整数的首段，研究大上墙力在固定 $n$ 下的同时出现。

[AllTips](proofs/AllTips.md) 已完成上述指数和逐点多窗积分。现在需排除所有选中窗同时有 $B_y\gtrsim p/m$，其中 $B_x/(mB_y)$ 可趋零或有正极限。起始得分取 $o(1)$ 时再用 AllWings。不要在固定 $z_h$ 内直接使用每个孔外紧集完整。

[AllClean](proofs/AllClean.md) 的每个点数版本已解除起始段固定孔外完整性的点数例外。固定正 $h$ 时只保证 $z_h$，且不控制 $h\to0$ 的误差常数。要用完整性与幂次开窗直接排除首段连续高压，仍需力学上的独立输入。

[AllWings](proofs/AllWings.md) 的支撑点上，若 $mg\le.51$，给定斜率的真实平衡有 $B_y<m^{.165}$。这一指数高过目前逐点数的选窗尺度，需要更低体力门槛或直接控制这类支撑点。

[EmptyColumns (4)](proofs/EmptyColumns.md) 是大上墙力的一种排除条件。清除共同零列时横距缩短，原来的两表接合条件未必仍成立。只能直接取得 $D_{\rm tab}$ 检验。即使通过反力比值检验，上墙力和横墙力仍可能一起增长。

[CommonLayers 定理 3](proofs/CommonLayers.md) 的同时高压条件适用于一个固定 $n$ 的子列及可数多个固定参数。还需一个由全局构型导出的共同限制，或对足够多的参数逐个排除这种高压。[ConeRepair](proofs/ConeRepair.md) 已让任意固定 $mg$ 都可承受修补费用。还需在同一点数达到足够的窄度，或压低压力估计中体力项的指数。

[PowerLayers](proofs/PowerLayers.md) 已在密度一上对全部合格网格实现 $5/32<\nu<1/6$ 的同步结论。若要用同一论证逐点强迫上墙力增长，需把 WallThreshold 的 $5/32$ 进一步降至 $1/9$ 以下，或改进同点数修补所需的能量退让。还需控制高上墙力本身。

[EighthCut §4](proofs/EighthCut.md) 已把 $5/32$ 降到 $1/8$。到 $1/9$ 还差 $1/72$。原内口乘 $m^{-1/2}a^{-4}P_*$，用 $a<m^{-1/8}$ 时无法直接吸收。

[OpenPatch](proofs/OpenPatch.md) 已将存在性变为同一得分、全局最大间距上的自由点条件。要排除无跳，仍需独立证明某个指定得分上能留下一个自由点，或证明许多网格合计的共同余量不可能全为零。若使用 [FrontTrades (4)](proofs/FrontTrades.md)，须控制连续密度的右尾积分。

[ScalarBridges](proofs/ScalarBridges.md) 排除了单凭多个网格的位置、两端数据、低压积分和分段严格凸性得到高压损失上界的可能。要动用平衡本身、实际全局分数的取值或其他未保留的性质。

[SeparatedBands](proofs/SeparatedBands.md) 已把小上墙反力的情形归约到很多不共点的接触障碍，下一步要限制它们的数量或合计传功。仅统计格标号缺失没有用。检验 (1) 无解比有缺标号强，但同时允许大的不规则分量。

[两次转弯](proofs/DoubleTurns.md) 只对有完整匹配的内矩形给出高度比较。即使外部环带费用可以忽略，最内区仍允许大批传力同时穿过不完整的夹层。

[InnerGate (17)](proofs/InnerGate.md) 把余下的乘积集中在横半径 $4m^{-.127}$ 的两尖。截力与 $\sum\sqrt{hN}$ 两个因子的下界都距现有上界 $m^{.008}$ 和对数。还未把每带的离格障碍强制放到矩形内，也未排除大上墙力。

[ScoreScales](proofs/ScoreScales.md) 在第一深窗给出真正的开窗连续损失上界 (7)，但只对达到投影检验的部分。还需找出一段得分水平，在这些水平上能使强制增高下降而余向量投影代价较小。扣去了水平流之后，即使接触保持等长，单条斜接触也可能有正代价。不能只计算新接触出现的次数。

[FaceDepth (2)](proofs/FaceDepth.md) 控制给定起点的连续开启幂次。未排除固定正孔中的四次根或更高层，也未给出该幂次律的有效半径。正则点上的高压段即使没有任何高阶开启也可能造成大损失。

[SupportBand](proofs/SupportBand.md) 保证一个斜率区间全部由孔外干净的真实最优者支撑。若无跳，这些下折可各自覆盖许多斜率。[PrescribedLoad](proofs/PrescribedLoad.md) 限制了转向时的荷载放大，但还允许沿同一方向传力、通过普通点绕开缺口，以及在若干异常重的贯穿链上承担所有三点路。须利用同一构型上多种压力的相容性，或排除不同下折接续覆盖。

[TransverseCuts (8)](proofs/TransverseCuts.md) 给单一支撑位置能覆盖的斜率下界。还不知道右可达的最优者是否必然在某处留下足够长的同向缺口。若形变在多排交错接续，可能每排都有朝外接触。

[DeepFaces](proofs/DeepFaces.md) 要求连续的支撑点在右支真正保持整链。[CrossedFaces](proofs/CrossedFaces.md) 限制无穷斜率时每个面里的得分损失、接触脱开和边界传力。但两种荷载未必分别使用同样的边，有限斜率下也没有统一的继续保持半径。还须在真实外框中检验多层铰接能否发生。

[WindowPins](proofs/WindowPins.md) 已给出固定部分点时极窄窗的全局连续例。解除固定时，外侧各支点都需要反力，且首项运动要能传到中央六边形外。能否用支点的反向力和实际脱开方向，排除这种开启在原问题中的实现？尤其要控制向两侧延伸到贯穿链后的代价。

[ExteriorOpening (3)](proofs/ExteriorOpening.md) 使上一个问题可以集中在六个切点附近及外部。每个闭值全局最优者删去中央六边形内缩区后，仍须判定是否能从同一位置增距。(9) 对块的净功没有墙力余项，但尚未控制外部速度积分。应研究能否进一步删去越过支撑线的点、把六个切点单独沿各条贯穿排处理，或得到外部压力的刚性障碍。

[FixedRows](proofs/FixedRows.md) 已把几何检验中的内侧带降至 $C_*d$ 个物理格距。[DoubleChords](proofs/DoubleChords.md) 已将这批内侧站点中的实际单边和截力界降至 $O(m)$（有界亏损），内缩到 $m^{-2/3}$ 时为 $O(1)$。

[JoinExterior (6)–(8)](proofs/JoinExterior.md) 需要估计全局最优者的外部速度。能否进一步只留接近一整条受压贯穿线、六个切点及墙面处的运动？即使得到一条整体增距的路径，若其最大位移远大于 $q\Delta E/m$，仍不能排除高压下折。

[TipClusters (8)](proofs/TipClusters.md) 把有体力时六口检验中的负功归到非锚点大分量。若 $m^{-.01}$ 量级切点邻域以外的 $O(m^{.042})$ 个非锚点不是孤立点，还需检查其连通性和能够支撑的荷载。[ChainAnchors](proofs/ChainAnchors.md) 已给出链中间点的反向位置误差和共线检验。仍需检验非共线的锚是否真能在正体力下维持多个分叉。该文 §4 的长路径只具备孤立的几何条件。

[WorkRoutes](proofs/WorkRoutes.md) 需要同一批受力路径横穿所有离格尺度，嵌套分量还要有正的净传入功。能否把两种选择耦合起来，使路径末段在有正净功的每一层分量内部？另需用满秩接触行检验传入路径上的分叉。

[TerminalEnergy](proofs/TerminalEnergy.md) 把有符号检验写成只看锚点对的二次型。尚须判断真实跨排传力能否同时产生足够的压短量和分叉费用。无附加边的调和延拓不保持物理接触长度。
[StripRank](proofs/StripRank.md) 用满秩排除狭窄三排例。[RisingBlockers (7)](proofs/RisingBlockers.md) 在合并近邻后排除切点分量的任意厚度三排延拓障碍。仍要控制深处体力和四排以上外锚，或直接把这些近邻间隙放进不同得分位置的比较。

[WallMemory](proofs/WallMemory.md) 第二份荷载需以小的墙力及残差费用承担得分项。能否直接用沿真实正则段的受力变化构造它，或由未通过 (4) 反推哪些承力行必须松开？

[PressureDrift](proofs/PressureDrift.md) 给出了使用归一荷载变化的检验。如何在高压正则段下界 $T$，同时控制 (5) 的相对下降率？能否只对承受主要弯折功的行跟踪后构型的松开量？

[CappedCapacity](proofs/CappedCapacity.md) 的上限可集中在打算追踪的行上。能否给 (14) 的跨支费用上界，或在无跳假设下证明必须出现开口量过大的整链？注意积分前的 $s d$ 费用在换支层上不能丢弃。

[DeepProjection](proofs/DeepProjection.md) 的 (9) 允许把上下两类路径的测试值与所有左右路径的下界直接比较。如何在确认完整标号的区间中消去上墙项？完整外排上 (8) 为 $g$ 级，但交叉项也可为 $g$ 级。在精确平衡处先检验有无横向全固定的整链。

[RowRelay](proofs/RowRelay.md) 在不假定孔边延拓的情形分出跨排增高或超额荷载。第二项容许在 $o(m)$ 条表外排上集中，不能从排时钟平均直接消去。第一项允许两次增高仅相隔一排，也包括断排。下一步要让实际斜接触的转向与跨排增高同时受限，并检验在正则段上连续移动集中荷载所需的转角。

[PairRelay](proofs/PairRelay.md) 在 $mg\to1/8$ 的网格上排除了每条竖力路只靠同一贯穿链两步传力的自应力。多步在同一单调段内可分享一份竖力，特别需要考虑一段细分成三份和许多小步的情形。跨排传递则需要控制斜步转向处由横移产生的误差。尚不能由路径增高次数判定真跳。

[BendingLoss](proofs/BendingLoss.md) 已将斜口单链一阶亏长的可能位置限制在离孔 $\gtrsim m^{-.232}$ 的例外短段。若法向截力为 $Z$、链流下界为 $q$、盘宽为 $B$，逐块用斜率时仍有 $(Z/q)^2 B$。例如尺度 $m^{-.08}$ 不能靠这一项得到 $o(g)$。还需检验例外位移与邻接接触的同时可行性。另有大量小流的换排问题。

[RankVariation](proofs/RankVariation.md) 已用有限条编号解决下述逐编号重复收费。在真实平衡中留下六口的负功。若无多次增高，孔边附近还必须存在对一切允许位置延拓都有效的带权障碍。接下来检验非零固定荷载、逐边小荷载、位移可重新指定的接触分别能否产生负功。

[CornerRanks](proofs/CornerRanks.md) 排除了自应力只满足下述第一项。对真实得分平衡，梯形左侧的传力未必为零，逐编号累加 $O(m^{-.165})$ 也未必够。应查是否可以只截一次、按实际带力格列分组，或者把付款直接从六个端口的负功扣除。对于自应力，需要区分路径上的同排分段和跨排增高。

[VerticalRelay](proofs/VerticalRelay.md) 把第一深窗起始段高压点限制到两个可重叠的情形。其一是竖力在斜切线附近经过 $>1.01g$ 的横向整链弯折。其二是在固定正量竖力路径上，去掉最大步后仍有 $\ge.002g$ 的横向增高。还需排查斜切线的负功、同排小步分摊与跨排接力。路径必须用实际高度定向。转向时的竖移不能由单个斜投影的位移替代。

[ForcedFlow](proofs/ForcedFlow.md) 已使整链流的必要下界适用于第一深窗起始固定正量中除 $o(1)$ 外的全部连续损失。还要区分大整链流的真实平衡和精确自应力。特别要查有无可能随间距频繁交换承压排，使每个正则点都有大最小流而没有一条链必须连续承担整个下降。若使用能量表中的高度范围作测试，要证明它在**实际接触**上也可用。

### 斜切点压力路线的历史缺口（已由 ForcedFlow 在上述起始段闭合）

[ObliqueWork](proofs/ObliqueWork.md) 已把斜切点正功排除到 $B_y\ge m^\nu,\ \nu>2/7$。第一项代价为核心的 $m^{1-\nu-5z/2}$，第二项为临近外层的 $m^{z-\nu+o(1)}$，其中核心高度 $r=m^{-z}$。在现有 $1/6$ 的压力门槛上仍差 $5/42$ 次幂。可尝试只在完整排上的小力部分付截断价格，减少 $ZQ/g$ 和 $ZBA/g$。另需研究有大整链流时能否处于真实正则段。

[ThinCore](proofs/ThinCore.md) 消除了斜切点最内层在定幅截断下的正功。还需处理长短截口之间的换排，特别是横距约为图高平方根的切线两侧。对每个短段重复使用整块的位移总变差会损失段数。即便 [NarrowStress](proofs/NarrowStress.md) 的体力已按短段计入，也要扣去这一重复。

[ReachArea](proofs/ReachArea.md) 和 [TiltedArea](proofs/TiltedArea.md) 降低了真实体力的起始费用。还需从倾斜截线传递到接触可换排的地方，特别是孔边以外、有实际体力的弱切向流。即使起始管厚只有一个格距，也不可用该界直接替代整个切点侧口的传力。

[AllExterior](proofs/AllExterior.md) 已付清自应力或高压点上全部固定孔外区域的剩余格功。[GrazingPorts](proofs/GrazingPorts.md) 与 [VirialRemainder](proofs/VirialRemainder.md) 用实际切口消去两处水平孔尖以及自应力的四个斜切点。在有体力时还需处理斜切线上逐边趋零的荷载形成的原子。即使完全排除，仍需区分大整链荷载的正则点与精确自应力。

### 其余压力问题

[TipBalance](proofs/TipBalance.md) 已排除 FirstClean 起始段的最短链在两尖承担 $Y/m$ 同阶功。剩下的 $B_y$ 可以很大，$B_x=O(mY)$ 与无跳也相容。还需约束孔尖外整链最小流及其余接触在自由边上的功。若用 (12) 继续向两翼测试，必须保留斜截口力，不能只取竖分量。

[WingBudget](proofs/WingBudget.md) 给出了位移积分界及近墙冲突上界。横移的积分小不能直接代替按荷载取样的估计，尤其不能排除单个水平排的集中。尚不能删除近墙折返的修正项。

[MovingTest](proofs/MovingTest.md) 给出两个点数之间保留外部缺数的比较式。[WedgeTransfer](proofs/WedgeTransfer.md) 已在较大孔上恢复有余距的实际外网。[FirstClean](proofs/FirstClean.md) 用共同偏移和截断总和排除了每个网格上除 $o(m^2)$ 个外的点数在起始高压点出现任意固定外部缺陷。此结论也适用于起始真跳点的自应力。需要在这两类平衡的共同限制之外找到区分条件。

[HexPins](proofs/HexPins.md) 的整数障碍可能是三色网络。[NoShortcut](proofs/NoShortcut.md) 排除全平面净缺一点时的两锚路径，[NoTripod](proofs/NoTripod.md) 又排除了任意单一符号的三臂叠加。还需处理两种相反分叉的相互抵消、贴墙缺陷和任意净缺口的无限尾。禁止把有限改动的净缺口上界直接用于无限尾。

[ChainCut](proofs/ChainCut.md)、[HeavyChains](proofs/HeavyChains.md) 和 [ExcessChains](proofs/ExcessChains.md) 消除了单条剩余边远大于上墙力的可能。FirstClean 推论 2 的取点已经排除通向孔外重载偏转的超额。一般能量和一般点数下仍需检验这些缺陷。整链最小流与自由边内的有符号功仍未付清。

[InnerArc](proofs/InnerArc.md) 和 [ArcTransfer](proofs/ArcTransfer.md) 在真实最优者上同时使用刚核的凸面边、有限翻转和实际压力。需要确定向内传递的弧能覆盖哪些大弯折。中断传递的缺边对两侧各要大力，仍可借助远处的接触传入。目前允许整片区域保持角度交错。

[LoadedStrip](proofs/LoadedStrip.md) 排除了任意截段的逐路高度支付法，也说明该反例无法直接延长。[GapDescent](proofs/GapDescent.md) 尚容许下传到实际横接触或横移急变。对大荷载水平间隙不能自动假定沿竖力的取样具有平稳性。

[OuterWork (8)](proofs/OuterWork.md) 在 $g B_x/B_y\to0$ 时强迫至少 $.40$ 的归一化有符号余功。要分清来自中部竖带、有限缺陷的收缩邻域、横力超过截断且不在最短贯穿链上的部分。还需研究 $gB_x/B_y$ 不小时最短链的曲率和得分支持。水平线测度上界本身不能用作开窗积分上界。

[ArmWork](proofs/ArmWork.md) 给出了实际正方形中两臂的远端距离限制。需要处理提前再度转向、将大荷载沿途分散给其他路径、在例外点改道与向孔的切线臂。即使成功排除普通高度的弯曲功，还需处理非普通高度及完整带的压力来源。

[LoadedGap](proofs/LoadedGap.md) 证明局部转向确实可产生负功，即使要求固定外部后的刚性。这个反例把横移送向右侧，并在两条无穷斜线传力。要检验它能否嵌入两翼，需计入斜线远端、水平墙、周围的高分替换和所有其他奇异点的功。特别要避免将可以加小体力解释为满足全域得分梯度平衡。

[AtomicGap](proofs/AtomicGap.md) 已排除分散到越来越多列的小荷载转向。剩下的是大荷载斜接触旁，某排有横移的向右正突变。换步后中段可能平移到突变另一侧。需研究无限平面或半平面的单调投影场和实际受力路径能否造成负的尾段功。

[WingPackets](proofs/WingPackets.md) 只迫使另有稀疏的竖力传递。它们在许多排中不走横步，仍可能由换斜向为其他列的弯曲提供水平反力。需要分开不转向的压力与真正换向的压力，尤其要检验竖力取样集中在单列尖峰时的端值比较。普通高度以外还有四个斜切点、局部有限例外和高度趋向 $\pm D$ 的区域。

[SmoothedWork](proofs/SmoothedWork.md) 已消除完整矩形的承载排例外。若直接删掉遇盘的整排，会多付 $BAZ$。若只删斜线并保留排，式 (11) 中的外层 $K_j$ 却还含删去部分的弯折，因而不能直接迭代。需要在实际图上排除此处的集中，或把它换成新的必要条件。

[ObliqueDisks (3)](proofs/ObliqueDisks.md) 已把截断后的余项限制到实际盘附近的短斜条。除以 $g+K_P$ 的步骤不能给出区外未截断平方功的小量。仅仅使斜条更细也可能留下全部需要的功。

[OrderedDisks](proofs/OrderedDisks.md) 进一步排除短缺陷链造成的集中。按总半径估计仍可能有同一横位置上的长缺陷链，尚需在长链上控制累积补偿，或者直接估计这种位置的实际法向力。

[CapacityIntegral (6)](proofs/CapacityIntegral.md) 中还需处理 $a_G$ 极接近当前能量的受力图。反向试验允许任意点重合，必须同时控制长度、墙标记和得分。[SupportGraphs](proofs/SupportGraphs.md) 的更早实现不能用于排除右斜率无限的开启。下一步专攻第一层的孔边传力和上述受力图。

[JetRemainder](proofs/JetRemainder.md) 排除了主幂与两倍主幂之间的所有项。当前不知固定正孔深窗上能否控制其常数和有效邻域。平方根次项已有 [有限公式](proofs/SecondBases.md)。高阶情形若主约束没有严格方向，尚不能使用这个计算法。原始最优构型的解析延拓目前也需要 [SecondSelection §3](proofs/SecondSelection.md) 的全组条件。

[ReverseScore (6)](proofs/ReverseScore.md) 的第二实现若存在，必须在无右延拓的分量内且得分严格更高。尚未在第一层深窗找到这样的实现。[FrozenStress (5)](proofs/FrozenStress.md) 可以换支、容许正受力模式部分脱开，所需的是一组能同时实现的点和墙间隙费用。未知能否对一个固定单位损失给出一致上界。不能只求起点全部行的平衡而漏掉 [ReleaseLayers](proofs/ReleaseLayers.md) 中的脱开。

[StrongPatch](proofs/StrongPatch.md) 的常数允许依赖块内顶点数。实际网格另有 $C\log m$ 物理半径的聚簇和孔边层，不能将其视为固定大小。[DyadicWork](proofs/DyadicWork.md) 有固定点数下的精确曲率份额，未知能否在收缩窗的正比例得分范围内使用。

[ExteriorArea (4)](proofs/ExteriorArea.md) 已将真跳以外的高压力需求转到固定孔邻域外的站点。当前要检验 [FourFlows](proofs/FourFlows.md) 的公共交会点能否集中在外部微观缺陷、墙角或整排接力上。结论保证交会点的分布，不保证从交会点出发的整路都能避开孔边。

[ResetBands (5)](proofs/ResetBands.md) 使无跳机制必须支付多次实际压力回升。若总次数为 $o(\log m)$ 就需要几乎非负的有符号平衡，若有连续竖直折点则有真正非负自应力。需要控制 [PressureChords (4)](proofs/PressureChords.md) 中负力的空间分布，或者直接约束可被同一段外力支撑的实际构型。仅靠逐段曲率和得分双边界仍允许无跳，见 ResetBands §5。

[InversePressure](proofs/InversePressure.md) 的上界允许在每一正则点选择任一真实最优者。要证明首单位有真跳，可设无跳并同时检验压力回升与 [TransverseFlow](proofs/TransverseFlow.md) 的横向费用。即使最短链传力占比不趋零，用整条水平常向量也只得 $O(g^2 B^2)$。待检验斜接触能否在各横链弯折间消除大部分横向费用，及高压下连续下折会否过多。

[ManyGaps](proofs/ManyGaps.md) 中多项式系数允许依赖网格，但同一网格须用同一批。若能在全部无跳窗上把未覆盖的局部变化压到 $o(m^\beta)$，总次数立方和有界会给正下密度，允许增长为 $m^\gamma,\ 0<\gamma<1/10$ 时会给多项式下界。目前还不能排除在不同点数或各次换支时出现系数依赖于长路径的许多不同方程。

[GapIntegral](proofs/GapIntegral.md) 已消去路径长度和上墙力。无跳必须有足够多的局部间隙超额变化。单个新脱离的间隙可使未经截断的对数积分无穷，故应使用加 $m^{-2}$ 的分母或 (3) 的加权总量。[LocalPoles](proofs/LocalPoles.md) 允许只对部分间隙给方程，但其余点对仍须付实际绝对变化。现缺真实最优图上的共同方程数或超额总量上界。

[MirrorAngles](proofs/MirrorAngles.md) 尚须排除大量同时涉及不同小角度的多边面或多边墙接头。[RhombusCone](proofs/RhombusCone.md) 给出两腰固定的严格正压力，故单用局部角隙和非负平衡不能排除菱形区。连续损失方面，[TwoPeriods](proofs/TwoPeriods.md) 的两个自由度不能用作 [AngleBudget](proofs/AngleBudget.md) 中的角数上界。一个方程块可以含任意多个角。

[PriceLower](proofs/PriceLower.md) 的幂次下界已覆盖固定超额 $v>0$ 的全部构型。[DeepRepair](proofs/DeepRepair.md) 另从有限点数见证恢复有界亏损，适用于 $mg\le.51$ 的收缩尺度。若要在实际 $\Theta(R)$ 上给出有限余项，还需控制离散门槛与该值的距离。尤其是接近速度锥边界时，端列区间可能很短。一个狭窄的冲突可以利用很多小峰，不能把单峰估计用于全部靠边界的冲突。

[TurnPrice](proofs/TurnPrice.md) 已把一对实际端点的冲突换成窄带上的整数费用，并允许水平和斜向分担。[EndOpening](proofs/EndOpening.md) 在分界左侧的附加高度问题上给出首项实现。多个重叠冲突的费用不能直接相加，分界右侧的能量如何限制冲突数和位置尚未解决。

[WallThreshold](proofs/WallThreshold.md) 加强了 [FirstUnit](proofs/FirstUnit.md)，已在 $c_0\le mg\le.51$ 的点数平均中排除首层开窗无跳时的低上墙力机制。当前缺口是 $B_y>m^{1/6-\eta}$ 时是否仍能连续支付第一个固定单位损失。还需研究这部分最优构型的实际竖力传递、得分覆盖及可能的连续开启。下文较早的压力指数差距仅描述各单项工具。

[TangentCuts](proofs/TangentCuts.md) 排除了在 $m^{-1/4}$ 小块中与上墙力相比过大的法向截力。单纯把法向截力沿物理高度积分会多出约 $m^{3/4}$，无法据此排除掠过切点的受压链及跨排接力。

[LevelWork](proofs/LevelWork.md) 从法向截力推进到切向功，目前缺口为三个方向各 $o(mr)$ 条标号线的压力集中、更小半径和切向功与窗口导数的定量关系。式 (12) 允许直接在所有排使用扣除局部横移后的弯折。

[TangentPaths](proofs/TangentPaths.md) 已在 WallThreshold 的高反力条件下排除大量切向力通过断开的例外排。未控制者包括例外贯通链、普通路径上落在指定斜条的横步以及小流量路径对功的贡献。

[FaceLines](proofs/FaceLines.md) 对无体力自应力已在固定斜切点方块处理所有近切向步。能否从刚核的细小严格转角导出更强约束，或通过正则分支的压力变化把无体力结果用于急降，仍是不同的问题。

[ReversePaths](proofs/ReversePaths.md) 和 [ReverseHeights](proofs/ReverseHeights.md) 的缺口在实际接触图。最近格点有总代价界，但不保证保接触。即使能保接触，逐排各一次换值也不能代替沿路径至多一次换值。需证明低反向高度的图只能覆盖不足的得分区间，或找出能跨过整个区间的图。

[DeepPath](proofs/DeepPath.md) 表明单靠格标号、固定正孔、运动的连通性及端点亏损量级不能排除连续急降。此路径在换桥时提前失分，且未控制 [WindowSum](proofs/WindowSum.md) 指定收缩窗内的最优运动。能否将这次开启推迟到最优构型必须换桥时，或证明在有界亏损下根本不能保持最优，仍未解决。

[SlipCost](proofs/SlipCost.md) 是得分亏损下界。要判定真跳，仍需控制真实最优者的缩短分布怎样随 $E$ 变化。[SharpSlip](proofs/SharpSlip.md) 的净缩短只在切点附近指定。它允许两侧更远处作补偿，且可用的半径依赖表余量。如何直接规定由两张表输送来的差值，是否必须在新的一批排上同时付出正费用，均未解决。

[FoldPrice](proofs/FoldPrice.md) 得到首个切向带上的整数费用公式。最低费用在换支时仍然连续。对中带的多个端点差，还需检查空间上可以并用的弯折。若只约束局部段的净缩短，[FoldArray](proofs/FoldArray.md) 已表明可以靠多重弯折同时达到最低首项。

[FrontStress](proofs/FrontStress.md) 已将固定正孔第一段 $0\le E\le1$ 的累计跳幅压到 $o(n)$。是否存在趋近 $1/4$ 或 $1$ 的真跳仍未解决。[ChainTransport](proofs/ChainTransport.md) 及 [LayerSum](proofs/LayerSum.md) 已完成此前夹层草案的加强。[PortPressure (1)](proofs/PortPressure.md) 保留孔尖截力和体力。[GrowingFace](proofs/GrowingFace.md) 已控制增长亏损的自应力和有体力时的干净侧块。[StartingCuts](proofs/StartingCuts.md) 得到有体力的起始竖力界。[PowerPressure (1)](proofs/PowerPressure.md) 已将截线估计推到随网格收缩的尺度，处理可变余量及实际体力。要与 [WindowSum](proofs/WindowSum.md) 的开窗总损失分离，仍须控制上墙力的累计量，以及有界上墙力时孔尖弯曲功的贡献。

[PowerWindow](proofs/PowerWindow.md) 已把 $mg\le.51$ 的必要压力门槛提至 $m^{11/10-\eta}$。由 [ShellPressure (9)](proofs/ShellPressure.md)，在有界上墙力下差距缩至 $m^{3/20+o(1)}$。尚须压低例外排和锥序误差的合计，或收窄首次损失的能量窗。整个恢复只保留了排块和中带所需的端点高度顺序，未保留原构型的接触图。

[ShiftWindow](proofs/ShiftWindow.md) 在整带平均意义下进一步将指数差距降至接近 $1/12$。当前斜线和转点需要 $m^{4\gamma+3\beta}\log(2m)$ 条坏线的预算，可平移范围只有 $m^{1-2\gamma}$。若只依赖现有总平方误差与统一锯齿前缀，就不能把 $\gamma$ 推过 $1/6$。

在整带固定正孔、远离最密端点的点数上，尚不知道 [TableThreshold](proofs/TableThreshold.md) 的急降窗口或 [HoleRounds](../paths/HoleRounds.md) 的更大窗口中能否保证一次有限点数真跳。没有从本分支推出 $A(X)/\log X$ 无界、幂次下界、正下密度、最终处处真跳或 $J(n)\to\infty$，也没有找到无穷无跳数列。

[IntegerPaths (5)–(6)](proofs/IntegerPaths.md) 把一个充分条件写成竖力及最短贯穿链荷载的积分。已证的单链界仍允许足够大的压力以承担全部损失。等高力偶论证只在精确直排上使用，在弯排上会产生额外竖向功。

## 跨点数传递的缺口

[两个空位](proofs/TwoOpen.md) 已在任意固定负错配轨道、有界参数处把全部可补回类排除到全局右迹以下。[精确量级](proofs/LogUpper.md) 已对固定 $p\ge2$ 证明同阶的端点及得分上界。尚不知能否在新尺度产生真跳，亦不知如何将上界推广至增长的 $p$。[有序最小值](proofs/OrderedPair.md) 给出参数 47 的更细单空位判据，$k\Gamma_k$ 是否无界尚待研究。

[参数 47 的四峰级](proofs/Full47.md) 已确定原跳幅的系数。少一点的匹配类也有 [ThreeMinima (2)](proofs/ThreeMinima.md) 的精确首项公式。[LostLeading](proofs/LostLeading.md) 已证 $\Lambda_k=2W_4-W_0-W_8=O(\sqrt{\log k/k})$。仍可能有 $O(\sqrt{\log k}/k^{3/2})$ 范围内的真跳。

[跨点数交换](proofs/Marginal.md)在有界亏损时辨认了增量的第一修正。低代价交换允许一次改变许多点，尚不知道能否只增删一个点就有同样的小误差。若跳到右迹后亏损已无界，目前只对截断跳幅证明了同样的双向差值界。

[参数 11](proofs/Eleven.md) 在负错配单空位匹配类中已经确定原双原子跳点处的常数项。还须排除不匹配的单缺陷，或给其足够强的上界。[有限运动判据](proofs/OpeningBall.md) 已在匹配类内排除整个窗口中的任意大小真跳。对参数 23 的双原子一级及 26、44，已知[直接删点者败给严格右迹](proofs/SignedVacancy.md)，尚无对应的上界。

参数 23 的[四原子一级](proofs/FourTransfer.md) 在匹配类中已经传递真跳。[ExactFour](proofs/ExactFour.md) 证明有限闭值精确等于最佳删点得分，跳幅首项完全保留。右迹是否也恰好等于严格直接删点得分仍不知道。这里要排除的是具有足够高得分的**严格**非匹配者。如果某子列上缺口组趋于非标准的全平面替换，尚不知相位质量约束和 $1/k$ 阶的得分修正是否仍保持。仅排除有限支集替换也还须处理平方可和尾部。[载荷条件](proofs/LocalLoad.md) 要求反例通过每个有限集合的实际接触满秩及正系数检验。若收益达到对数平方量级，另有 [指数下界](proofs/SlowTail.md)。

[平面单缺口的角度加权](proofs/VacancyAngles.md) 证明平方可和重排的非平凡反例必须有一点离最近格点超过 $3/8$ 个格距。[原单位边的限制](proofs/ShortBonds.md) 还表明，在原相位的任何最近格点指派都必须有重复标号，或有一对相邻标号的距离超过 $\sqrt3$。全平面问题仍未完全解决。

[平移相位定理](proofs/GenericPhase.md) 则对任何单缺口重排都给出无重号的最近格点编号，允许在编号前整体平移格子。重号点对数的相位平均严格小于一，因而有非空开集可以使用。逐面插值得到全平面保向同胚。

[移动未用标号](proofs/MoveHole.md) 消去了相位变化所带来的位移限制。只要有一个无平局、无重号的相位使每条原单位边的新长度都不超过 $\sqrt3$，重排便平凡。因此参数 11 的删点后无跳或参数 23 的四原子级删点后保跳若在无穷子列失败，相应平面反例在每个无平局、无重号相位都必须有相邻标号的距离严格大于 $\sqrt3$。

[六条径向射线](proofs/RadialBudget.md) 进一步给出定量的必要条件。在每个这样的相位，按不计重的原单位边求和，必有 $\sum_e(l_e-\sqrt3)^+>.04186$。这里 $l_e$ 是变形后的长度。

[六点环的两条路径](proofs/TwoArms.md) 用代价不增的重编号把下界提高到 $5/58=.08620689\ldots$，同时给出不依赖相位选择的点对必要条件 (11)。

[相位面积与单边超长](proofs/PhaseGap.md) 给出无重号且无平局的相位占比 $>.08$。若非平凡反例存在，占全部相位 $>.034$ 的一组可用相位中，每个相位至少有一条原单位边的实际长度超过 $\sqrt3+10^{-6}$。长边不必属于 Delaunay 剖分，排除这种情形仍是开放问题。

[单格线排除](proofs/OneLine.md) 已知每个可用相位都有至少两条长边，且不全共线。[双长边排除](proofs/TwoLines.md) 已将数量提高到至少三条，允许两条长边共面。尚不知能否排除三条以上，特别是多个面连成的带状区域。

## 连续下折

目前沿全部整数得到 $V(n)\to\infty$，尚无显式速度。把 $mg$ 放到增长的范围时，[SlitWork](proofs/SlitWork.md) 的递推乘积可达 $\exp(Cmg)$，[PinnedStrip](proofs/PinnedStrip.md) 也需要 $o(1/m)$ 的初始墙带误差。仅有面积收敛不足以支持这些步骤。

平方根系数有常数倍上下界。系数的极限、有限点数首项余项的统一范围以及同一条分支向更深压缩的延拓都没有证明。[统一开启](proofs/UniformOpening.md)已经证明每个右侧子尺度上的双边常数倍估计，尚不知道相对误差能否一致趋零。归一压力有逐点下界和积分上界，尚无同阶的逐点上界。

## 几何与复核

较长的依赖链是自由边局部律、指定相位拼接、截断胞二阶抵消、尾段功、精确贴墙带和有限速度对偶。局部与整网版本的输入须分开核对，尤其不能在微观缺陷处自动补回三角格。现有计算核验只覆盖[证书说明](certificates/README.md)中列出的有限部分。

## 边中点窗口

[NeckBudget](proofs/NeckBudget.md) 第 1 节把连续损失扣去四角缩放的贡献。剩余项与两轴完整跨墙流只差 $O(n^{-1}\log^2 n)$ 的归一化压力。要从三次律得到真跳，仍须将过流积分严格压到相应常数之下。临界左侧的[向上换支](proofs/UpwardSwitches.md)已给大量全局共存，方向与 $K$ 相反，不能借此推断右侧的 $J$。

## 接近满网的缺位规模

[过渡点数](proofs/StripCapacity.md) 对正错配证明，共同的端点首项在至多 $C k/\log k$ 缺位时已经失效。该结论不蕴含任何内部跳跃。尚未证明失效一定需要这个数目的缺位。收缩孔时，全局得分急降的上界和下界还留有次幂以下的差距。

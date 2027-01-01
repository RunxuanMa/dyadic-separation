# 固定中央孔、连续下折与真跳分离

**已暂停。** 最新交接见 [Pause](Pause.md) 和 [OrderedCheckpoint 第 41–42 项](OrderedCheckpoint.md)。第 42 项仅为待审草稿。

本目录为独立研究分支 `research/bulk-jumps`，几何输入以 `bbeec0a` 为基线。以下是研究证明稿，可按链接逐步审查。没有把局部极值、极限不连续或候选构型计作有限点数的全局真跳。

[给主线的交叉核对说明](ForMain.md)列出了整网可直接使用的部分，以及固定正孔和负错配的适用边界。

[LongObservations](proofs/LongObservations.md) 用孔边的一小段消去交替运动。[FastLong (4)–(7)](proofs/FastLong.md) 在九窗的另一份实际得分估计中可不计外部短排，完整长排的横边和两墙隙须超过 $c_\gamma m Z$ 的相对开隙速度才要计费。若只靠完整横排，则须同时通过两份检验。

[TrimRows (5)–(7)](proofs/TrimRows.md) 在不计长排横边后，还可逐个正则点删掉开隙最大的正比例小批短排，包含两端。若仅靠短排，则每个快速得分层必须有正比例短排同时张开。比例在孔外余量之后选，仍须估计斜步、墙隙和孔层。

[NoLongCost (1)–(2)](proofs/NoLongCost.md) 从实际得分下降上界中同时去掉孔外所有长排横边，包括不完全接触的排和两墙端。新增的 [ShortObservations](proofs/ShortObservations.md) 只读短排横边与两族斜边。反方向删除在短底排相位会留下非零运动。对九窗所余缺口见 (6)。

[SparseOpenings (1)、(6)](proofs/SparseOpenings.md) 同时只计正开隙并控制计费行的当前间隙总量，无需孔外完整匹配。[LogOpenings (3)–(4)](proofs/LogOpenings.md) 将九窗共同检验从常数个得分单位扩展到 $Y\asymp n^{b_*/2}$，按 $dy/(1+y)$ 积分后，无跳时要求的快速开隙贡献至少为对数级。尚无相反的几何上界。

[OpeningRates (5)–(6)](proofs/OpeningRates.md) 把九窗真实连续损失限制到**正向开隙**，不再另计水平速度越界。孔外只需近接触格邻及墙隙，任意薄的固定孔边带中另计固定长度内的点对。[FillStress (1)](proofs/FillStress.md) 是补入这些行后的有界辅助平衡。它不能替代原接触力。尚未压下累计开隙。

[ProbeFlow](proofs/ProbeFlow.md) 用同一间距处的点群平移检验最优性，[ProbeWork](proofs/ProbeWork.md) 则用连续运动的速度，把九窗连续损失定位到水平速度越界或未接触的阻挡间隙打开。见 [OrderedCheckpoint 第 36 项](OrderedCheckpoint.md)。

[WholeWall](proofs/WholeWall.md) 先定第七宽度的孔带，再允许任意固定错配常数。它把包含两处孔尖高度的全墙反力估计用于每个充分大整数的同范数九窗。[TwoSidedNorm](proofs/TwoSidedNorm.md) 证明上墙反力积分乘 $N$ 后，与真实连续损失有双边同阶比较。尚未在九窗总和中得到严格缺口。

第七宽度精确极限的全墙估计见 [TipEntry](proofs/TipEntry.md)。在精确 $R=R_7$ 的第一重极限，若得分平衡的上墙力 $\gtrsim m^\nu$，固定 $\nu>1/2$，或取非零非负自应力，则 $Eg B_x/B_y\to1$，包含两水平孔尖高度的反力。较低门槛时用 [SeventhTips](proofs/SeventhTips.md) 和 [PhaseTargets](proofs/PhaseTargets.md) 在密度一选网上得到几乎所有正则起始层的斜功小量。两项量词不同，均未推出真跳。研究记录见 [OrderedCheckpoint 第 31–34 项](OrderedCheckpoint.md)。

新的高度场约束见 [HeightTangents](proofs/HeightTangents.md)。第一深窗及第七宽度各自的起始比较序列上，任一完整带极限场的绝对连续导数几乎处处满足 $\partial_t^a v=|\partial_x^a v|$。因此不能让两种斜向在同一面积上都有正的连续增量。证明从 [FrontTiles](proofs/FrontTiles.md)、[FrontReplay](proofs/FrontReplay.md) 到 [NoSlowPlateau](proofs/NoSlowPlateau.md)，按各段丢失的能量补排。对照 [ZigzagRise](proofs/ZigzagRise.md) 的实际截口平衡及 [ZigzagSwap](proofs/ZigzagSwap.md) 的原间距替换。此项仍未消去 [SlowTrace](proofs/SlowTrace.md) 中沿单路的升高。

当前第一深窗的斜切点结论见 [HalfReaction](proofs/HalfReaction.md)，反力条件已降至任意固定幂次 $\nu>1/2$。从上墙力归一的真实竖力路径看，足够高反力处两长排口之间的正回落消失。对完整长排，[Accordion](proofs/Accordion.md) 给出有力的局部小折叠，[AccordionSwap](proofs/AccordionSwap.md) 在同一间距严格提高相邻四排同相时的全局得分。两项都还没有给出连续损失总额的严格缺口。

[InnerSections](proofs/InnerSections.md) 把斜切点的反力门槛降至 $m^{3/5+\epsilon}$。[RowSlices](proofs/RowSlices.md) 在第一深窗选两截口，对每条实际长排切分前后容量，排除把整份功交给许多小振幅排的模型。残余压力与真实连续损失的缺口见 [Open](Open.md)。

[研究交接与恢复位置](Pause.md) 区分完整证明稿和未完成草案。

## 第一深窗的两处切位

最近一轮的顺序记录在 [OrderedCheckpoint](OrderedCheckpoint.md) 第 11–18 项。先读 [NineBudget](proofs/NineBudget.md) 的正则得分恒等式，再读 [ThroughLevels](proofs/ThroughLevels.md) 的两完整带路径恒等式。二者计量不同。

* [ChannelCheck](proofs/ChannelCheck.md)、[BothSides](proofs/BothSides.md) 核对独立分支 research/honeycomb 的 869a23e 和 5b053b1，并在同一对端点使用两翼比较。
* [RankSplice](proofs/RankSplice.md)、[NoStraight](proofs/NoStraight.md) 排除全部避孔直路的正量回落。收回分数时允许同点数比较能量的微小退让。完整带口取 $R<d<T$，所有回落共同只剩中央两切位。
* [TangentDrop](proofs/TangentDrop.md)、[OuterTangent](proofs/OuterTangent.md)、[NoReturn](proofs/NoReturn.md) 排除非负自应力和足够大真实上墙反力下的切位回落，含另一端恰好直达的情形。不能由此推出原得分窗有跳或无跳。

2026-12-31 UTC 已恢复。[斜号重排](proofs/ChordSigns.md) 核对[暂停草稿](drafts/TimeChords.md)中的弦内延拓，修正 (c) 的重复扣费，见[有限检验](certificates/chord_signs.py)。

[弦的水平平衡](proofs/ChordBalance.md) 与 [无原子截力](proofs/DiffuseWings.md) 去掉移动开口限制。任意固定错配下，一条中央断排翼有正横功就要求该线的法向力有原子。含奇异连续部分时也适用。见 [符号及选排检验](certificates/chord_balance.py)。

[按荷载选排](proofs/LoadQuantiles.md) 以 $O(N^{-1/2})$ 的积分误差逼近所有真实横移标记。[三晶向的局部传播](proofs/LocalChords.md) 把超过两侧迹的部分归到入口和法向力原子，允许原子稠密。见[有限核验](certificates/load_quantiles.py)。

[滑动极值的变差](proofs/RowFilters.md) 与 [受力交叉区进出比较](proofs/FanTransfer.md) 在实际平衡上比较两种斜向投影的局部尖峰。适用于有集中力和多次转向的区域。见 [有限检验](certificates/row_filters.py)。

[截力原子与六条直线](proofs/StarTrace.md) 识别了任意内点放大后的全部臂力。小球内六线以外的总力为 $o(r)$。[真实投影标记](proofs/StarMarks.md) 在各臂有单侧分布，交叉点守恒一阶矩。见[有限核验](certificates/star_trace.py)。

[沿晶向平移](proofs/StarShift.md) 与 [三向交叉点总预算](proofs/StarBudget.md) 在同一实际应力上同时处理三族直线。各线新产生的正负超出量合计不超过宏观功原子总量的两倍。见[有限核验](certificates/star_budget.py)。

[长平弦](proofs/SideChords.md) 把截断阈值扩到两迹之间任一非减曲线。[功通量分解](proofs/AxisFlux.md) 证明宏观功与真实功之差恰为可数条线上投影矩变化的负和，局部全变差可求和。见[有限核验](certificates/side_chords.py)。

[抽离任意名次组](proofs/TrackSwitch.md) 给有两种外臂轴向的三角格力网重接定理，内部可同时用三种方向。见[整数核验](certificates/track_switch.py)。

[受力外臂的延长](proofs/ArmExtension.md) 保留实际截线上的全部荷载标记。[缺一轴的交叉点](proofs/TwoAxis.md) 按两口分位比较，去掉这些点上的全部正增长费用。见[独立核验](certificates/two_axis.py)。

[三轴重接](proofs/OuterTracks.md) 保留全部水平外臂，同时抽出两种上行出口。[外侧超出量](proofs/OuterTransfer.md) 在真实交叉区把两个出口的费用分摊给互不相交的两段入口。见[路径核验](certificates/outer_tracks.py)和[独立有理对偶检验](certificates/outer_transfer.py)。

[同侧比较](proofs/OpenSide.md) 在一侧水平臂为空时把两出口都和这一侧比较。右臂非空时，单轴式的费用可由[精确三叉](proofs/SplitTurn.md)取等，两轴合计的加强仍可能成立。见[核验](certificates/open_side.py)。

[受力名次末段](proofs/RankTails.md) 保留六臂原来的全部水平力，允许同时移动各上口从右起任意份数。给出所有相容下口分配的有号比较。见[有理检验](certificates/rank_tails.py)。

[有序标记](proofs/OrderedMarks.md) 统一各点所用的受力名次。[名次截断的功](proofs/TailMotion.md) 在内截断收回横步费用，[两向合计](proofs/TailFlux.md) 消去所有交叉点的正来源。还剩斜号逆向时的全取费用和工作区边界。见[有限检验](certificates/tail_motion.py)。










[三窗孔尖独立对齐](proofs/BentPatches.md) 及 [有限替换与点数恢复](proofs/FiniteRepairs.md) 给出同一距离下真实拼接的分差下界，允许两侧窗口的点数误差抵消。

[按受方剪裁接触](proofs/WindowClipping.md) 给出可行的三窗操作与断缝时真实得分的双边界。

[两组斜向接回与实际得分](proofs/TwoSlantReset.md) 允许小片保留全部供方接触，核对与受方未动点的分离。[锚排及三角形中位数](proofs/MedianCut.md) 研究孔边最后几层的竞争者。

[任意深度的加权堆积](proofs/RampPacking.md) 利用逐三角形的区间证书解出上述平直锚排问题，覆盖所有单位分离点集并给出内部边长余项。

[无锚半平面](proofs/FreeRamp.md) 去掉锚排，给出精确取等分类及底排的绝对误差界 (3)。在任意直线切开只留一侧也能用。

[总纵深的线性稳定性](proofs/DepthStability.md) 允许任意多排，常数不随长宽变。[孔尖梯形重填](proofs/CapReset.md) 在同一物理间距下检查任意内部缺陷，只对外圈给格位假设。

[经验势的分层比较](proofs/CapPotential.md) 允许用到宽度 $c\sqrt m$、层数有界的受方孔边，并给第一次替换的分差。

[任意点团挡住的格位](proofs/BlockedDepth.md) 及 [按阻挡关系扩张](proofs/ReachReset.md) 去掉梯形轮廓。从单点即可检验有限点数的严格改进，离格大时必须有幂次长的阻挡路径。

[任意亏损的配对](proofs/DepthError.md) 结合格相位刚性，将纵深亏损换成截断位移和。[改进的阻挡路径](proofs/ReachScale.md) 中一次实际替换就能按离格距离绝对和收回得分。

[斜向运输定理](proofs/TiltTransport.md) 给任意有限点团的绝对配距上界，**不截断、不乘直径**。用 [局部通量](proofs/LocalFlux.md)、[逐层恢复](proofs/FreeLayers.md) 和 [斜截线与二维扰动](proofs/ConeDepth.md)。得分梯度可逐点偏离格法向一个固定小角。

[真实孔边的总离格量](proofs/ArcOrder.md) 在六个切点的小弧上，推到距孔边任意固定厚度，得到 $o(m)$。[单侧接回](proofs/ArcLift.md) 按各排作平移，使用 [实际短边费用](proofs/SeamTerms.md)。

[整段切点弧的幂次估计](proofs/ArcPower.md) 和 [台阶接缝](proofs/StepSeams.md) 将这条界加强到 $O(m^{1-\delta})$，厚度 $m^{1/10}$，含六个切点，并控制外侧原三角形带权缺陷。

[最后各排占位](proofs/ArcThreshold.md) 由同一个真实最低势决定，允许幂次稀疏例外。[可移植的多排台阶](proofs/MatchedSteps.md) 在所有实际窗口的最优者中都存在，每一排都保留一条指定真接触。安全移植严格亏分，切口限制其传力。

[二维折块](proofs/SlantFan.md) 可在真实得分梯度下向两个尖端接触集中压力，固定支点时严格局部最优。[法向功估计](proofs/NormalWork.md) 对真实外部的传力作进一步限制。

[双前沿分层](proofs/FrontLevels.md) 逐高度约束例外排上的压力。在第七宽度的极限排除孤立重排以有限往返改变左右份额。

[斜切线上的力与位移](proofs/RayTransfer.md) 及 [过切点的弯曲功](proofs/RayLoss.md) 适用于两个孔带。将其应用到远墙力比需 $R_7$ 的高度结论，尚不能移至 $1.29$。

[过斜切点的实际同排链](proofs/RayColumns.md) 和 [按链和尺度合计](proofs/RayBundle.md) 给出更小的超额压力上限。用 [ray_bundle.py](certificates/ray_bundle.py) 核对幂次和边界对数。

[侧面开口的斜夹层](proofs/SlantLayers.md) 及 [相邻链的两口功](proofs/SlantPairs.md) 将超额反力门槛进一步降到 $m^{3/4}\log^3(2m)$，见 [幂次核验](certificates/slant_pairs.py)。

[斜切线通道宽度](proofs/RayWidth.md) 和 [在任意多次换排后比较](proofs/RaySwitches.md) 保留超额压力的两端投影，取中段的半整数步数。见 [指数和转轴核验](certificates/ray_switches.py)。
[中段排号](proofs/RayLabels.md) 由真实链的法向偏差所占列数排除换排。
[两翼的实际功](proofs/RayWings.md)、[首次越列记录](proofs/RecordRows.md) 和 [斜切点的超额反力界](proofs/SlantRecords.md) 用法向路径的排号取代横向总路程，见 [幂次与记录核验](certificates/slant_records.py)。

[近墙斜路](proofs/WallRoutes.md) 和 [单翼的得分改进](proofs/WingDiamond.md) 将中央开带的正量横功归到近墙一对高度反序的口和沿途近乎取等的投影，见 [有限格核验](certificates/wall_routes.py)。

[单排的上下两侧](proofs/TwoTails.md) 对竖向截力有密度的翼排除固定条数的实际排集中做全部横功，见 [尾部计数核验](certificates/two_tails.py)。

[横排中途截断](proofs/RowMoment.md) 和 [任意多排接力的限制](proofs/WingRelay.md) 对每条线给出所需的截力宽度与法向高差，与 [计数及换向核验](certificates/wing_relay.py) 同用。

[超过两侧横移的荷载](proofs/ClippedMoment.md) 和 [开口位置的分布](proofs/WingSweep.md) 使用有方向的平均及沿真实路径的阈值比较，允许任意固定错配。核验见 [clipped_moment.py](certificates/clipped_moment.py)。

[不等厚截口](proofs/UnequalCuts.md) 用较厚侧的平均方向处理奇异截力，见 [有向抵消核验](certificates/unequal_cuts.py)。

[整条翼段的两口比较](proofs/WingTraces.md) 把实际弯曲功限制到两侧宏观横移的差异，包含竖力原子、竖墙和斜切高度。见 [边界符号核验](certificates/wing_traces.py)。

[三个方向的实际接触功](proofs/LinePower.md) 及 [各受力线的合计不等式](proofs/StrainPower.md) 使用孔外位移的单侧迹，保留真实受力点的集中。见 [有理数核验](certificates/strain_power.py)。

[中央薄带的实际功和两口读数](proofs/CentralCut.md) 对所有固定错配给出严格空缺，能区分承担功的密度部分与转向所需的原子。见 [循环移位及系数核验](certificates/central_cut.py)。

[九窗反力积分](proofs/NormWork.md) 在 $R_7$ 的固定邻域得到比值下界 $EgB_{\rm far}/B_y\ge1-\epsilon$。共同整数范数 $N$ 可取得很大，首段的上墙反力积分除以段长至多为 $O(1/N)$。由 [孔尖高度的稳定性](proofs/StableRoof.md) 和 [完整排带的功界](proofs/ForwardWork.md) 推出，仍有从反力到真实得分的换算系数。

[局部高段替换](proofs/DelayedWaves.md) 和 [相邻重载排](proofs/PairedRows.md) 也用于 $1.29$ 深窗。[整表容量的严格增长](proofs/StrictTables.md) 把一个反力分支的中央支撑宽度上界改成 $2\sqrt3R$。

[精确正孔的首阶得分](proofs/SevenRecovery.md) 给出 $R_7$ 下侧的三段形状。先有七个步挤在一起，再走两条界线，接表后按 [CentralRoof](proofs/CentralRoof.md) 在两孔尖前各加高度 $0.14033717\ldots$。门槛上界另见 [PowerTables](proofs/PowerTables.md)，直接用宽 $m$ 的表。

[全部长短排](proofs/MovingRows.md) 和 [逐带守恒](proofs/FrontBalance.md) 处理其中第二段的实际隔排接触和上墙大反力。任意竖力分解的斜段净变化绝对值之和在积分中趋零。

[每个点数的起始段](proofs/AllClean.md) 用 [同点数保分比较](proofs/SameTransfer.md) 在任意固定 $mg$ 正紧带上排除外部缺格，适用于全部充分大整数的多个第一深窗。证明顺序为 [CapTrace](proofs/CapTrace.md)、[CollarScale](proofs/CollarScale.md)、[SameTransfer](proofs/SameTransfer.md)、[AllClean](proofs/AllClean.md)。

[AllWings](proofs/AllWings.md) 将两翼预算推至同点数比较的全部起始序列。大上墙力和自应力的整链流检验也可逐个点数用，后者仍要求 $mg\le.51$。

[共同空列](proofs/EmptyColumns.md) 不限小错配。当上墙力支配体力且 $B_x=o(m B_y)$，中央截线上的竖力在极限中只能落入一组总宽受排高表容量限制的区间。

[同范数九窗](proofs/NineGrids.md) 核查用户三窗消元，将选网推广到任意固定长度和任意三个位置。这里始终是一个点数、不同网格。

大上墙力情形另见 [SlantSwap](proofs/SlantSwap.md)。通过交换斜步次序，可以处理按格位高度集中却不撞到横移跳变和墙的路径。

[横移水平集](proofs/RowLevels.md) 继续去掉了错配上限、两端高度及尾差假设。重点是 (5) 两类半无限分支的符号。

另一条路线用[原孔的显式范围](proofs/SeventhRadius.md)和[严格排高表比较](proofs/SeventhForce.md)。在一个第一层能量约 $1.32006$ 的固定孔带上，已排除上墙反力相对于 $1+B_x/m$ 无界。

[接头分侧](proofs/SeamSplit.md) 和 [远处侧墙](proofs/OuterShare.md) 进一步在精确孔宽两侧得到 $B_{\rm far}/m$ 与 $B_y$ 的双向估计，误差为体力常数倍。

[等号的两条界线](proofs/TwoFronts.md) 给出任意逼近 $R_7$ 精确容量的表对在末 $7/8$ 各排的强制形状。

[按高度分配横流](proofs/OrderedPower.md) 在小上墙力与高压并存时，将几乎全部最小横流配给孔尖附近的嵌套障碍，所有前缀都控制误差。

[三窗链比较](proofs/ChainComparison.md) 给实际受力排的错位下界及一族具有准确接触链和外载的局部模型。模型没有实现夹层接触平衡。

[更内的截力](proofs/InsideCuts.md) 和 [侧面下陷](proofs/SideSag.md) 排除由孔尖中央的局部折起独自提供横压。真实平衡还必须在两翼出现有定量下界的向孔位移。

[独立压缩高度](proofs/ShallowPower.md) 用九窗中较小的红色反力门槛，将供功和截力移到 $O(m^{.700})$ 物理高度以内。

[打开水平缝](proofs/FallingCut.md) 用首次跨越斜格线的次序控制向下平移传播的面积，允许没有干净标号的自由边。

[孔尖重铺](proofs/TipRefill.md) 和 [排除低层供功](proofs/LowPower.md) 利用全局得分比较将低层几何费用降为小量。红色见证还须在物理高度 $m^{.525}$ 到 $O(m^{.700})$ 间供功。

**该中间层现已排除。** [MiddlePower 定理 1](proofs/MiddlePower.md) 将第一深窗中小上墙反力的高压候选全部排除，适用于每个充分大的合格网格。[分段重铺](proofs/TieredRefill.md) 管低层，[分带筛盘](proofs/AnchoredDisks.md) 和 [斜向总变差](proofs/AnchoredGaps.md) 管中间层。尚未解决大上墙反力。

[全点数压力界](proofs/AllPressure.md) 与 [孔尖功及上墙积分](proofs/AllTips.md) 进一步给出 $X\le C(m^{1.1109}M+mY)$（固定孔外完整时）。九个无跳窗的起始连续损失在共同得分层上都要有 $B_y\gtrsim p/m$，两尖贯穿链弯曲功均为 $o(B_y/m)$。

[论文 VII](https://github.com/RunxuanMa/dyadic-separation/tree/4615e3d/papers/turns) 的五份修订已同步到本目录。平衡约定及左窗匹配见 [Inputs](proofs/Inputs.md)。使用 [PinnedStrip](proofs/PinnedStrip.md) 时，短底排允许首长排有一个例外列，必须保留前两层的费用。

## 最主要的结果

记 $F_n(t)$ 是单位正方形中最小间距至少为 $t$ 的 $n$ 点最大无序欧氏距离和。$J(n)$ 数内部真跳，$K(n)$ 数连续向下折点，$V(n)$ 只数其中右导数为 $-\infty$ 的点。详见[结果与量词](Results.md)。

* [平方根折点](proofs/RootTurns.md)给出 $V(n)\to\infty$，故 $K(n)\to\infty$，沿全部整数成立。每个给定的固定正整数 $r$ 和每个充分大的 $n$，都可在指定的接近饱和但有固定正孔的密度带内找到 $r$ 个不同的 $t=1/m$。各点的平方根损失系数为 $\Theta_r(n^2)$。
* [连续损失](proofs/ContinuousTurns.md)给出这些点各自都有宽度 $\asymp_r n^{-2}$ 的无跳窗口，窗口中的实际下降为 $\asymp_r n$。[逐点压力下界](proofs/ForcedStrip.md)与[统一开启](proofs/UniformOpening.md)还给出右侧每个子尺度上的双边估计 $F_n(1/m)-F_n(1/m+h)\asymp n^2\sqrt h$。若先固定 $m^2-3q^2=1$ 的网格，窗口可同时覆盖整带 $\Theta(m^2)$ 个点数，累计纯连续损失 $\asymp m^4$。
* [第一段精确得分](proofs/FrontCost.md)与[两翼传力](proofs/FrontStress.md)在固定正孔、$mg\asymp1$ 的正错配上分离了 $0\le E\le1$ 的损失。累计连续损失为 $nmg\,C(\alpha n/m^2)+o(n)$，累计跳幅为 $o(n)$。更深处的[贯穿链组估计](proofs/ChainBlocks.md)仍依赖竖力。
* [统一急降](proofs/UniformWindows.md)与[排高表临界值](proofs/TableThreshold.md)研究更深的另一个窗口。在适当的固定带上，单个点数的实际下降至少为 $(1-o(1))n m^{1-\epsilon}$，覆盖整带整数。这里 $1.2913021019141568998<E_*\le1.2958203125$。尚未分离该窗口的连续份额。当前没有由本目录证明的 $A(X)$ 新下界。
* [一阶经验测度](proofs/BoundaryDerivative.md)与[跨点数交换](proofs/Marginal.md)证明，在同一固定正孔带、有界亏损的条件下，点数改变量 $u$ 趋于无穷且 $|u|=O(\sqrt n)$ 时，扣除体项和表面项的增量是 $o(\sqrt n |u|)$。可将单次足够大的真跳传给同一间距附近一整段整数。该推论需要一个起始真跳。

## 不限小错配的修补

[ConeRepair](proofs/ConeRepair.md) 在任意固定 $0<c_0\le mg\le C_0$ 上给出 [DeepRepair](proofs/DeepRepair.md) 的两种真实网格修补，取 $m^{-\gamma}\le\epsilon$、任意固定 $\gamma<1/6$。证明在每个完整段仅加入小系数的斜向不减表，逐排核算全部横步及断口误差。[有限核对](certificates/cone_repair.py) 包含许多小高度差同向受损的测试。

[PowerLayers](proofs/PowerLayers.md) 对同一点数、任意固定正错配带内的全部合格网格求和。逐点无跳窗在几乎全部共同相对损失层必须有 $p>m^{1+\nu}$，$\nu<1/9$。在同一个自然密度一集上可取 $5/32<\nu<1/6$，并同时要求 $B_y>m^\nu$，在一段固定正长度的初段还可要求孔外完整及 $p\le Cm B_y$。

[EighthCut](proofs/EighthCut.md) 把实际压力的体力项从 $m^{37/32+\epsilon}$ 降到 $m^{9/8+\epsilon}$，上墙力项仍为 $m^{1+\epsilon}Y$。高压时的整链功和两尖局部功可在 $1/8<\nu<1/6$ 使用。[幂次核对](certificates/eighth_cut.py) 逐项检查尺度切分。

[FrontTrades](proofs/FrontTrades.md) 证明强前沿分量数、反向平台和交换率恒等式。[有理核对](certificates/front_trades.py) 检查截断及原子。[OpenPatch](proofs/OpenPatch.md) 在孔外小圆内同时给正比例的点增加相对间距 $\lambda$，精确全局得分代价为 $\asymp n^2\lambda$。每个首单位所漏得分在相应最大间距上都有维数至少 $cn$ 的等得分族。

[ScalarBridges](proofs/ScalarBridges.md) 可同时在所有选定开窗内用连续严格凸的小弧替去原跳幅，保持任意有限个闭值观测和开窗首尾读数，且不增加低压损失。这是标量模型，没有真实构型。

[SinglePort](proofs/SinglePort.md) 的逐链竖功界及[幂次核验](certificates/single_port.py) 结合 [SeparatedBands](proofs/SeparatedBands.md)，在同点数的多个开窗上排除由小上墙力且只有少量接触障碍夹层的平衡承担正量连续下降。

[压缩横坐标](proofs/ColumnCollapse.md) 与[短层扣力](proofs/SignedShort.md) 直接估计实际端口功。[两次转弯](proofs/DoubleTurns.md) 与[少数厚层](proofs/SparseGaps.md) 估计两端高度比较误差。

[偏心起始带](proofs/WiderStart.md) 和上述四项合用得 [InnerGate](proofs/InnerGate.md) 的逐点多窗必要条件。[有理幂次检查](certificates/inner_gate.py) 可单独重放。

## 固定点数的共同得分层

[CommonLayers](proofs/CommonLayers.md) 证明首单位的对数及截断压力计数。若 $J(n)$ 在无穷子列上有界，则在更细的同一子列、同一个满测度的相对得分层集合上，除有限个参数外，所有固定网格参数都要求 $p/m\to\infty$。这些参数在每个开孔带、指定同余类中均有无穷多个。[有限核对](certificates/common_layers.py) 仅检验算术和开窗截断。


## 固定正孔深窗的阅读入口

* [桥接格](proofs/BridgeGrid.md)、[双表分界](proofs/SlitTables.md)、[多层阈值](proofs/SlitHierarchy.md) 与 [九个分离窗口](proofs/NineBands.md) 确定全局得分损失的位置和量级。解析价格与端值构造见 [SlitCapacity](proofs/SlitCapacity.md)、[FixedEnds](proofs/FixedEnds.md) 和 [CapOpening](proofs/CapOpening.md)。
* [有限表宽](proofs/FiniteBridge.md)、[跨网格求和](proofs/WindowSum.md) 与 [孔尖弯曲功](proofs/TipWork.md) 分离了首窗一部分连续损失。仍未决定其余份额能否完全由连续变化承担。
* [截断高度](proofs/ClampedCuts.md)和[滑动最大值](proofs/SlidingPorts.md)用于[孔尖分层求和](proofs/ShellPressure.md)。在亏损和上墙力有界时，正则压力至多 $C_\epsilon m^{5/4+\epsilon}$。实际体力存在时不要求孔尖起始截线无力。
* [夹层传力](proofs/ChainTransport.md) 及 [改进求和](proofs/LayerSum.md) 给一般压力界。[例外圆盘](proofs/ThinDisks.md)、[外带压力](proofs/OuterTransport.md)、[边界平方](proofs/BoundarySquares.md)、[有限缺陷尾界](proofs/ClusterTails.md) 和 [局部包络](proofs/LocalEnvelope.md) 给局部估计。[竖力传播](proofs/VerticalCone.md) 之后分成两条结论，分别见 [自应力](proofs/FacePressure.md) 与 [有体力的实际平衡](proofs/PortPressure.md)。[增长亏损下的截力界](proofs/GrowingFace.md) 给出有限侧块的求和，以及对非负自应力的推论。
* [孔边中段的传力](proofs/CollarStress.md) 与 [孔尖下方的斜截线](proofs/StartingCuts.md) 处理含得分体力的起始项。在 $d=O(1)$，$a=m^{-1/7}, h\asymp a^2$ 时，起始带平均竖力为 $O_N(Mm^{-3/7}+m^{-N}Y)$。
* [带符号的竖截流](proofs/SignedPorts.md) 在坏夹层内作逐排分部求和，控制孔尖端口的弯曲功。
* [移动孔边余量](proofs/MovingDisks.md) 与 [外侧端口求和](proofs/ExteriorMesh.md) 闭合了侧区的尺度依赖。[真实压力上界](proofs/PowerPressure.md) 在 $d,B_y$ 有界时给 $p=O_\epsilon(m^{4/3+\epsilon})$，也给出增长上墙力下的积分界。
* [保留实际排块](proofs/RowIslands.md)、[同网格修补](proofs/RowRepair.md) 和 [幂次窄窗](proofs/PowerWindow.md) 给出 $c_0\le mg\le.51$ 时的开子窗。能量宽度 $\asymp m^{-1/10}$，窗内下降至少 $n(m^{1/1000}/2-C)$，压力不超过 $m^{11/10-\eta}$ 的全部连续下降只有 $O(nm^{-\eta})$。
* [平移点数求和](proofs/ShiftWindow.md) 把整带平均能量窗宽降至 $O(m^{-\gamma})$，可取任意固定的 $\gamma<1/6$。比较的两个点数相差 $\asymp m^{2-\gamma}$，没有用到相邻删点或任何起始真跳。
* [首单位连续损失](proofs/FirstUnit.md) 已排除低上墙力下的孔尖集中机制。对 $0<\eta<1/18$，除 $o(m^2)$ 个点数外，若所取首层开窗无跳，则首个固定单位归一化损失中 $1-o(1)$ 须在 $B_y>m^{1/18-\eta}$ 时发生。仍允许上墙力更大的连续下降。证明用[短横段竖力](proofs/SmallCuts.md)、[端排平方差](proofs/GapSquares.md)和[例外盘内的测试](proofs/BrokenPorts.md)。
* [切点传力](proofs/TangentCuts.md) 在允许体力的实际平衡上，将四个斜切点的法向传力估计推进至第一层开启的面积尺度。尚需测量沿切线的传力和功。
* [斜切点弯折功](proofs/LevelWork.md) 对单方向的[排内极值](proofs/RecordWork.md)测试按高度同时组合，从而计入互相遮住的峰谷。在半径 $r=m^{-1/4}$ 的外侧小块中，除三个方向各 $O(m^{-1/14})$ 比例的标号线外，其余全部切向弯折功之和至多 $C m^{-1}(M+m^{-1/16}Y)$。例外线上的力尚可能集中。
* [精确延拓满接触排](proofs/MarkedWork.md)在所有指定排保留真实高度，其他排的水平测试功同时非负。[上墙力门槛](proofs/WallThreshold.md)因此把首单位中的必要上墙力提高到 $m^{1/6-\eta}$。这里 $0<\eta<1/6$，允许舍去密度趋零的点数和趋零的损失份额，仍未排除更高反力。
* [斜切点的实际传力路径](proofs/TangentPaths.md)在上述高反力条件下估计路径流量。去掉 $O(m^{-1/100}Y)$ 的切向流后，任何经过例外排的路径都必须沿同一排的唯一接触链横贯小块。对其他路径，未控制的切向弯折只能在少量指定步上。
* [中央面上的整条格线](proofs/FaceLines.md)在自应力下恢复宏观边内部的每个格标号。任一刚核的相应长边上，至少 $cm$ 个不同接触方向集中在 $O(m^{-2})$ 的角区。斜切点固定方块的近切向功至多 $C Y m^{-3/2}\sqrt{\log(2m)}$，包括缺陷区。
* [反射转角](proofs/MirrorAngles.md)把相反转角配对，排除只靠三角形、菱形和两边墙接头锁定中央长边的情形。局部有[第一排支撑分类](proofs/ArcSupport.md)及[两腰固定的严格正压力例子](proofs/RhombusCone.md)。
* [两个墙距](proofs/TwoPeriods.md)把正则全图的角度方程分成至多两个可动块。[角度横穿计数](proofs/AngleBudget.md)在整段累计真实连续损失，不按实际换支次数计费。[固定方程的例外能量](proofs/RegularAngles.md)只含有限个代数数。以上均需另查方程复杂度或路径条件。
* [局部长度和孔边权](proofs/WeightedKorn.md)把真实最优导数分给固定半径内的非接触间隙，无需同一格标号、短接触路径或低上墙力。[间隙积分](proofs/GapIntegral.md)给出整个收缩开窗无跳时必须累积的对数变化下界。[复代数例外值](proofs/LocalPoles.md)把局部变化率和多项式次数联系起来。
* [同一网格上门槛的移动](proofs/ThresholdMotion.md)允许任一方向改变目标孔。[跨点数统计间隙方程](proofs/ManyGaps.md)给出一种二择一结论。若整带几乎没有跳幅，就必须有许多点数的最优者在急降时使用给定代数方程族以外的局部运动，准确数量与方程次数有关。
* [反压力积分](proofs/InversePressure.md)按每个单位得分损失的接触转动，给出允许连续下折和任意换支的上界。[横向费用](proofs/TransverseFlow.md)把它等价地写成单个最优者接触图上的二次最小化问题。
* [得分上限下的反向最大方形](proofs/ScoreCapacity.md)只用接触和墙图。[深窗积分](proofs/CapacityIntegral.md)将第一层几乎全部对数损失归到真跳和新出现的图。[支撑图](proofs/SupportGraphs.md)给出一次更早实现强迫真跳的判据。
* [循环移位的锥比较](proofs/CyclicCone.md)把转向误差化到局部横移增量。[斜切点的平均高度测试](proofs/SmoothedWork.md)在完整工作矩形中消去全部高压例外排，控制每条路径按 $g$ 截断后的总功。
* [缺陷附近的弯折](proofs/ObliqueDisks.md)容许全体高分最优者的例外盘。路径若在临界尺度用到大量弯折，弯折必须集中到盘附近两组短斜条。
* [按顺序检查缺陷](proofs/OrderedDisks.md)给出一个能控制盘内弯折的判据。例外盘若不能在法向排成足够长的链，则全部切向路径按 $g$ 截断后的平方功之和为低阶。
* [二次矩判据](proofs/SquareTail.md)允许薄层两端横移不同且随位置变化。[实际排极限](proofs/StackLimit.md)和[集中竖力](proofs/WingPackets.md)说明普通高度上若有正量横边弯曲功，必另有只走斜步的竖力集中在零比例的列上。
* [有力斜步旁的横间隙](proofs/AtomicGap.md)用纯斜路径上的两步交换，把上述零比例列缩到有界格距。若有正量弯曲功，某条斜接触负担固定正量竖力，附近另一横步比单位距离至少长 $c g$。
* [可精确实现的负尾段功](proofs/LoadedGap.md)给出带力菱形周围的无限网。固定任一有限区域外部后速度锥为零，可加体力。局部条件仍容许负的矩差。
* [两条斜臂的远端限制](proofs/ArmWork.md)在实际翼段上从正量弯曲功推出单点大荷载转向。有孔外余量时，一侧正比例的端排必须比直达所需距离长 $c g$。
* [投影余量](proofs/ProjectedMass.md)和[外侧接触功](proofs/OuterWork.md)按水平线计弯曲。上墙力归一为一、体力趋零时，外侧常规部分付不到 $.60$ 的功。剩余功和墙力比满足 (8)。
* [三排反例](proofs/LoadedStrip.md)在有界荷载下逐路高度差为零，弯曲功仍有正下界。任意加点也无法延长其端口的平衡。[横步下传](proofs/GapDescent.md)将这种障碍推广至实际最优者。
* [刚核内侧支撑](proofs/InnerArc.md)与[逐排转角交错](proofs/ArcTransfer.md)给出真跳处的一个选择。凸面边的微小转角逐排传下去，或有一对接触同时承受大力，且翻转会撞上一条短间隙。
* [沿折线截力](proofs/ChainCut.md)控制任意近水平链上流量的总变差。[大力贯穿链](proofs/HeavyChains.md)和[超过截断值的横力](proofs/ExcessChains.md)将高压下的每条剩余边限制到 $O(Y)$，并将每个固定超额限制到通往孔外重载缺陷的有界多条链。
* [六角范数延拓](proofs/HexPins.md)把重载偏转变成一个固定半径的整数证书障碍。[单方向捷径](proofs/NoShortcut.md)用面变差在全平面净缺一点的极限排除任意长度的两锚路径障碍。
* [有向周长](proofs/StarPerimeter.md) 和 [三臂](proofs/NoTripod.md) 再排除所有同号分叉。可以增添任意一个自由锚而保持两两图距离限制。
* [移动势比较](proofs/MovingTest.md) 用同一平滑核测量两个点数的真实归一化损失，在源端保留每个固定外部缺数组的正费用。
* [中带平滑](proofs/SmoothStrip.md)、[楔内保幅](proofs/WedgeRows.md) 和 [保留得分的修补](proofs/WedgeTransfer.md) 将该比较落实到较大孔的真实右迹，允许两套网的奇偶性不同。
* [起始下降的完整标号](proofs/FirstClean.md) 在每个网格上除 $o(m^2)$ 个点数外，控制开子窗起始一段损失中的全部最优者。若无跳，可抽到所有固定孔外紧集都无标号缺陷的高压点。对应余横力全域至多 $2/\sqrt3+o(1)$（上墙力归一）。
* [两翼位移预算](proofs/WingBudget.md) 进一步限制这批最优者的横移。靠近同一竖墙时可有的两端高度冲突至多 $O(D^2)$。
* [固定孔尖邻域的实际弯曲功](proofs/TipBalance.md) 在起始段将两尖处全部最短贯穿链的功压到 $o(Y/m)$，并将 $B_x$ 压到 $O(mY)$。仍须区分大上墙力与精确自应力。
* [全部固定外部的功上界](proofs/AllExterior.md) 从两翼伸到整个开孔外部。两种晶向都穿孔处，剩下晶向的接触功也不给出正的极限。
* [六个切口](proofs/GrazingPorts.md) 和 [整链最小流下界](proofs/VirialRemainder.md) 在 FirstClean 起始损失 $o(1)$ 后的真跳处给出 $\sum r_P>.35mB_y$（充分小的固定正孔）。高压点若不满足，则必须有斜切线集中，且单条受力边的荷载可趋零。
* [自由边可达面积](proofs/ReachArea.md) 把测力弧上带体力的管厚估计推进到一个格距。[两方向截力](proofs/TiltedArea.md) 给六个切点的起始横截线，体力费用降到 $O(M(a^3+d/(ma)))$。
* [短截线压力](proofs/NarrowStress.md) 与 [薄矩形配对](proofs/ThinCore.md) 对斜切点上真实得分平衡的全部切向流量成立。横半径 $m^{-9/50}$、纵半径与其平方同阶的内层，除去总量 $o(Y)$ 的流后，各路径的切向位移右端都不超过左端。
* [换排与截断](proofs/ClippedPorts.md)、[各横位置的法向力](proofs/OffsetCuts.md)、[斜切点的功](proofs/ObliqueWork.md) 在上墙力至少 $m^{2/7+\epsilon}$ 的起始高压正则点排除了四个斜切点的正功。即使许多逐渐减小的荷载在极限形成原子，也有 $\sum r_P>.35mB_y$。
* [正增量排的测试](proofs/OpenRows.md)、[避开大块缺陷的短截线](proofs/FlatCuts.md)、[起始损失的整链流](proofs/ForcedFlow.md) 把所需上墙力降至 $m^{.165}$。在每个适用网格几乎全部点数的开子窗内，起始固定正量的损失除 $o(1)$ 外只能由真跳或有大整链流的正则点承担。
* [实际竖力路径](proofs/VerticalRelay.md) 把上述条件加强到单条路径的增高。在正量从底墙到顶墙的竖力上，须在四段斜切线附近遇到大于 $1.01g$ 的整链弯折，或在去掉路径最大一次所计横向增高后仍有至少 $.002g$。用到了[墙边的表价格](proofs/WallExcursion.md)及[小质量路径的功](proofs/FlowTightness.md)。
* [无体力的斜格线检验](proofs/CornerRanks.md) 用 [临界横排](proofs/CriticalRows.md) 的两翼位移、[首次跨线](proofs/TangentApproach.md) 的投影比较和中央面一侧的法向平衡，排除了自应力只靠一次大弯折传力。第一深窗起始段若真跳，每份自应力都要在正量路径上多次增高。
* [有体力的斜格线检验](proofs/RankVariation.md) 用 [固定比例截口](proofs/CompactPorts.md) 和沿斜线的平均位移，把定量比较降到有限条截线。若高压真实平衡没有上述多次增高，任意满足总位置误差界和外部固定条件的延拓，都必须让原接触的加权投影超长至少达到常数倍 $g$。
* [斜切口单链弯曲](proofs/BendingLoss.md) 用 [孔边起算的法向截力](proofs/TallCuts.md) 和沿链高度的截断，排除无格标号核心承担一条重载链的首阶亏长。尚未排除更外侧的短缺陷段。
* [同排两步以外的增高](proofs/PairRelay.md) 在 $4m^2-3k^2=1$ 上用[整链端点高度](proofs/ChainRanges.md)和平方和到半整数的距离，排除同一贯穿链上至多两步承担当路全部增高。结论要求正量路径，带体力时保留接触延拓例外。
* [跨排竖力或贯穿链荷载集中](proofs/RowRelay.md) 用 [单调段与排时钟](proofs/RunClocks.md) 允许每一路扣去整排增高。若仍有增高的底顶路径不足固定比例，最小流超过 $5B_y$（指定网格上 $128 B_y$）的贯穿链必须有大量超额荷载。真实高压平衡无需孔边延拓条件。
* [按得分尺度计连续损失](proofs/ScoreScales.md) 把两侧全局最优者同时代入中间的真实平衡。[扣去水平贯穿流](proofs/HorizontalRemoval.md) 后，一次达到校正增高判据的正则得分长度至多 $g h/(2\tau)$，允许任意多次连续折点和换支。
* [开启深度](proofs/FaceDepth.md) 把[论文 II 的逐层删除](proofs/NestedFaces.md)定位到嵌套凸面。第一深窗有界亏损的有限深度至多 $O(m)$，无需预设全部接触落在参考格上。
* [预先指定压力](proofs/SupportBand.md) 在同一批点数上同时恢复整段斜率的支撑构型。对[支撑处的实际平衡](proofs/PrescribedLoad.md)，上墙力与预定斜率同阶，最短贯穿链流再乘一个 $m$。在固定外部区，连续三次由支撑边通往背面的缺口点路只有 $O(q^2)$ 条（按点数计长度）。
* [无朝外接触的截线](proofs/TransverseCuts.md) 只按各排最小力和有符号弯曲计费。在指定压力 $q$ 的支撑位置，斜向连续缺口长度至多 $C(mq)^{1/3}$，水平至多 $C(m^2q)^{1/3}$。
* [按保留行定位发散荷载](proofs/RightTiers.md)、[逐面首项功](proofs/FaceWork.md) 与[正反两图配对](proofs/CrossedFaces.md) 给出每个活动面必须脱开的行和幂次。[第一深窗](proofs/DeepFaces.md) 的连续支撑点必须在右侧真正保留至少一条完整最短贯穿链。
* 反方向的[任意深度连续开启](proofs/PinnedZigzag.md)、[深窗布点](proofs/PinField.md)、[两排全局换点](proofs/TwoRowTrap.md)和[固定部分站点的全局值](proofs/WindowPins.md)。自由点可占固定正比例，真实得分在能量宽 $\exp(-\Theta(2^d))$ 内连续损失 $\Theta(n)$，深度 $d$ 可达 $c\sqrt n$。固定点没有原问题要求的平衡。附[精确核对](certificates/pinned_zigzag.py)。
* [首项功的逐点路径](proofs/MotionPaths.md)、[近切向通行障碍](proofs/TangentStops.md)、[分块平移](proofs/CapBlocks.md)和[真正的外部可增距判据](proofs/ExteriorOpening.md)。检验每个闭值最优者时可删去中央六边形内缩区，并控制首项位移及实际平衡。附[整数和有理检查](certificates/cap_blocks.py)。
* [有界排余量的外部检验](proofs/FixedRows.md) 用截线角变差控制行程，中央六边形内缩量改为 $C_*d/m$。有界亏损时内部只留固定物理厚度。附[投影重数核验](certificates/fixed_rows.py)。
* [两斜向](proofs/SideSlopes.md)和[两条短弦](proofs/DoubleChords.md)允许实际体力，给出中央六边形内缩 $m^{-2/3}$ 后与墙压无关的截力界（有界亏损）。[有限增距拼接](proofs/JoinExterior.md)用同一工具控制真实连续损失，将内侧的净功交给过渡区的外端速度。附[投影与插值核验](certificates/double_chords.py)。
* [自由边截口功](proofs/ArcWork.md) 与 [有限分量的精确接回](proofs/SmallClusters.md) 将第一深窗的负功障碍缩到六个切点。[连通缺陷定理](proofs/TipClusters.md) 用真实荷载，适用于预定支撑和初段连续损失。附[代数与指数核验](certificates/tip_clusters.py)。
* [长链与分叉点](proofs/ChainAnchors.md) 对反向位置检验给出共线锚的充分条件和有界张旋转格覆盖分叉点时的直径障碍。附[分数核验](certificates/chain_anchors.py)和两个锚的尺度反例。
* [传入切点的功](proofs/WorkRoutes.md) 在同一张受力图上从 $O(g)$ 离格误差走到 $1/3$ 以外。另有各门槛同时嵌套的净功检验和[有理核验](certificates/work_routes.py)。
* [分量的边界二次型](proofs/TerminalEnergy.md) 用真实荷载计算两两格锚的压短量。给出不看角度的分叉费用和[消元核验](certificates/terminal_energy.py)。
* [三排格锚](proofs/StripAnchors.md) 对三排内的任意多锚给边长接回的充要条件，最小删边费用恰等于跨排紧路与连接边的装载量。[小图与受力例核验](certificates/strip_anchors.py) 包含锚对检验会漏掉的严格正功。
* [越出排带的接触](proofs/StripRank.md) 结合满秩和真实距离和的三点变分，排除任意分叉的窄三排障碍。[计数核验](certificates/strip_rank.py)
* [有限上移检验](proofs/RisingBlockers.md) 对真实全局最优者合并近邻非锚点后，排除六个切点旁任意厚度的三排延拓障碍。计入剩余体力项。[有理核验](certificates/rising_blockers.py)
* [两次荷载检验](proofs/WallMemory.md) 用第一份荷载计位移，第二份计得分，不要求两点间的最优支相同。[例子核验](certificates/wall_memory.py)给出一次平方根开启的系数。
* [压力的变化](proofs/PressureDrift.md) 用中心处荷载的一次导数比较跨支的两个得分，保留旧接触在后构型上的松开量，给出单尺度和多尺度的连续损失上界。[精确核验](certificates/pressure_drift.py)包括改变标号的后构型。
* [有限得分尺度的凸检验](proofs/CappedCapacity.md) 对每个接触分别设上限。单行上限一精确，追踪多行可用截线。按得分积分抵消一次项，得 $h d^2/2$ 型余项。[有理核验](certificates/capped_capacity.py)。
* [转向与开启深度](proofs/ProjectedPaths.md) 每点用一个变量逐轮检验刚核。[深窗三类路径](proofs/DeepProjection.md) 证明可删去第四种端点组合，并给出带得分力时的近似平衡误差积分。[有理数核验](certificates/projected_paths.py)。
* [随动平方费用](proofs/MovingSquares.md)和[偶步转向](proofs/EvenRoutes.md)使[实排修补](proofs/DeepRepair.md)可用于接近根号级的亏损。保留长短排并按断口间的排区间收取费用，同一点数得到 $9/2$ 次幂，允许稍大的目标孔时为三次幂。
* [有限门槛](proofs/FiniteProfile.md)给出同一批点数上随能量超额同时收缩的三次幂亏损下界。[逆向选点](proofs/InversePopulations.md)另选至少 $c m^{17/9}$ 个点数，在一个深窗内同时给出二次幂上界和 $9/2$ 次幂下界。
* [支撑压力](proofs/PressureChords.md)把连续下折处的压力回升限制到**每个**最优者的实际墙力区间中。[深窗内的多次回升](proofs/ResetBands.md)说明上述所选点数若无跳，单个第一层收缩窗内必须出现趋于无穷次的连续下折，且总共覆盖一整段高压力。
* [力多边形](proofs/ForceArea.md)精确计入真实得分体力。[孔外面积](proofs/ExteriorArea.md)给出孔邻域外不同方向的反力乘积和对连续损失的上界。[四路分解](proofs/FourFlows.md)以同一批站点同时支撑横向和竖向贯穿路，允许两墙力之比无界。
* [有限杆系稳定性](proofs/WeightedBars.md)区分内部转动和它所能承担的荷载。[端口功](proofs/StrongPatch.md)把固定大小缺陷的首阶功化为整步路径的水平缩短量，另有[半代数复核](proofs/PatchWork.md)。
* [逐层接触功](proofs/DyadicWork.md)给出固定点数下每种右迹奇异性的力学分配。对于 $2^{-k}$ 次开启，扣除起始跳幅后，接触功占损失的份额依次为 $1/2,1/4,\ldots,2^{-k}$。
* [分层平衡](proofs/FrozenStress.md)在右侧受力模式上用线性检验和二阶锥规划恢复精确幂次及系数。式 (5) 把首项延伸成有限区间的损失上界，保留每一条脱开约束的实际间隙。[逐层脱开](proofs/ReleaseLayers.md)在起点全部约束上给出另一个检验。
* [用起点数据计算系数](proofs/JetBases.md)只需枚举 $dn$ 条起始行的子集，不用事先知道右支。[反向系数](proofs/ReverseJets.md)给凸问题本身的完整分类。[二阶余项](proofs/JetRemainder.md)证明任意深度都有 $a h^\beta+b h^{2\beta}+o(h^{2\beta})$ 的右迹展开。
* [次项选择](proofs/SecondSelection.md)给出平方根开启的线性次项。[并列组枚举](proofs/SecondBases.md)处理下确界只由逼近序列给出的可能性。十二点的十六种选择及两个镜像赢家有独立精确核验。
* [反向最小得分](proofs/ReverseScore.md)给出有限点数下强迫真跳的判据。右侧全局最优者的任一固定正受力模式，在起点若有第二个可行实现，就必有真跳。
* [反向墙的路径对偶](proofs/ReversePaths.md)将正则段必需的大上墙力写成了实际接触图上的路径条件。[反向高度](proofs/ReverseHeights.md)给一个无需保格的有限凸优化。首单位中若能连续支付全部损失，则按损失计几乎处处，该图可多容纳的反向高度至多为 $O(gm^{-1/6+\eta})$。另给出有格标号时的二值路径判据。
* [原孔的显式范围](proofs/ExplicitHole.md) 把带权表面界及第一层双表分界核对到 $\sqrt{b/\pi}<.0013$。在原孔即有 $1.2958203125<E_c<1.29600$ 的每一个临界值，并能取右侧严格增长的孔。
* [连续穿过第一层的竞争路径](proofs/DeepPath.md) 在同一批标号上把最小间距严格增加，距离和严格下降，降幅与固定深窗的全局降幅同为 $\Theta(n\sqrt m)$。路径在临界值前就会落后于最优值，尚不能断言最优值连续。构造分为[逐排替换](proofs/RowSweep.md)、[两道桥](proofs/TwoBridges.md)和[四片开启](proofs/CapMotion.md)。
* [切向缩短的费用](proofs/SlipCost.md) 把六个支撑方向的逐排缩短量开平方再加权，给出所有可行构型的归一化得分亏损下界。证明用[锥平均](proofs/ConeAverage.md)保住排增长系数。[连续双弯](proofs/SharpSlip.md) 在固定次临界间距、另行指定局部接触链两端净缩短的问题上达到最低首项。
* [窄带整数费用](proofs/FoldPrice.md) 和[多重弯折](proofs/FoldArray.md) 确定规定局部格段净缩短时的最低首项。外距 $a$、厚 $w\ll a$ 的窄带需约 $a/(2w)$ 对弯折。先由[条件化锥平均](proofs/ConeRows.md) 恢复上升和下降各自的预算，再以整排归并达到费用下界。相邻整数的最低费用在换支时连续。
* [中带计价](proofs/PaidBridge.md)允许下、上端点的高度和超过一。[可变斜线](proofs/MovableRays.md)与[转向的整数费用](proofs/TurnPrice.md)从实际端点冲突推导必要费用，[端点开启](proofs/EndOpening.md)在附加能量限制下给出首项匹配的构造。
* [全局价格](proofs/PriceLower.md)对全部可行构型证明，先固定 $v=E-\Theta(R)>0$ 后令网格增大，$\alpha(\mathcal B_n(m)-S)/(nm\sqrt g)$ 的下极限至少为 $c_b v^{9/2}$。几乎每个支撑参数 $R$ 可用指数 $3$。此处仍是总亏损。

## 相邻点数与负错配

[三角形拼接](proofs/TileStrip.md) 和[过渡点数](proofs/StripCapacity.md) 给出只删 $O(k/\log k)$ 点就能同时跨越横竖宽度的构造。正错配取 $m-\sqrt3 k/2\asymp1/m$ 时，为了使 $m-1/T_{N-p}$ 达到 $k^{-\gamma}$（任取固定 $0<\gamma<2$），所需最少缺位数 $p_\gamma$ 大于每个固定 $k^{1-\epsilon}$ 而至多 $C_\gamma k/\log k$。负错配上允许以 $p$ 对数倍长度松开横排，得到 $N(\ell T_{n-p}-1)/B\gg\min(p^2\log^2 k,k^2)$。

[净投影与得分](proofs/Outgoing.md) 把上述有界缺位时的得分增益写成中央缺口的投影通量、间距、缺口位置费用和外部非负费用。取得 $\gg\log^2 k$ 的增益要求 $\gg\log k$ 条自中心附近出发的斜段，沿前 $ck$ 步都保留向内至少 $cB\log k$ 的位移投影。

[载荷与传递判据](proofs/LocalLoad.md) 将把匹配类推广至全局所需排除的平面单缺口限制到一类严格受力的极限。它们的实际单位接触对每个有限支撑都须满秩，同时支撑一个明确的径向或常向量载荷。此判据对闭值和右迹均适用。[指数下界](proofs/SlowTail.md) 进一步表明，若少一点能取得对数平方的得分增益，则单缺口极限一定还具有双边指数尾。

[固定少点时的精确量级](proofs/LogUpper.md)证明，任一固定负错配轨道、每个固定 $p\ge2$ 上，$T_{n-p}-T_n\asymp (\log k)^2/k^5$。在原点数的有界参数窗，少点后的最高分相对最优直接删点的增益为 $\Theta((\log k)^2)$。[外部位移界](proofs/ExteriorMax.md)适用于任意有界数目的净缺口，允许缺口靠墙、处于角部或彼此靠拢。在每组缺口外距 $C\log k$ 处，真实物理位移为 $O(B\log k)$。两个上界都包括 $p=1$，两个同阶下界只对 $p\ge2$ 证明。

[从两个空位开始](proofs/TwoOpen.md)，在任一固定负错配整网的有界参数处，同时对 $2\le p\le\epsilon n$，少点后的全局严格右迹比所有能原地补回到原点数的构型高至少 $c(p+\log^2 k)$。间距还能严格增加 $c(p+\log^2 k)/k^5$。这个结果包括只删两点的情形，无须假设单空位刚性，仍允许少点后有独立的全局真跳。

[有序最小值](proofs/OrderedPair.md) 将参数 47 删一点后匹配类的跳幅写成 $C_k\Gamma_k/k+O(k^{-2})$。这里 $\Gamma_k$ 用两列真实有限价格比较得到。前五个受检网格上 $\Gamma_k=0$，尚未判定更小的跳跃。核心估计为[单点删除的双向求和](proofs/KernelSums.md)。

[单格平移](proofs/UnitShift.md) 和[跳幅首项消失](proofs/LostLeading.md) 进一步把参数 47 删一点后的匹配类跳幅压到 $O(\sqrt{\log k}/k^{3/2})$。原点数全局跳幅为 $.4310002838\ldots/k+O(\sqrt{\log k}/k^{3/2})$。因此在参数 23 和 47 的四峰级，少一点后的匹配类分别保留全部首项、失去全部首项。两条删点结论若要推广到全局，尚缺全平面单缺口性质或其他排除非匹配竞争者的办法。

[参数 47 的精确跳幅](proofs/Full47.md) 对原点数无条件给出 $k$ 倍全局跳幅趋于 $47 c_1(2-\sqrt3)/16=.4310002838\ldots$。少一点时，[三个一维最小值](proofs/ThreeMinima.md) 决定单空位匹配类跳幅的首项，由单格平移进一步得到上述零比例。证明用[抵消前的八个正位置](proofs/SignedSimplex.md)及[含负步的有限定位](proofs/SignedLinks.md)。若全平面单缺口性质成立，少一点的结论同样适用于全局。

[参数 47 的有符号构造](proofs/SignedFour.md) 表明，在 $(-1,4)$ 轨道的四峰真跳 $t_4$，删 $1\le p\le ck$ 点的真实严格右迹比所有直接删除结果高出 $.0021$ 以上。单空位匹配类的闭值和右迹有相同的常数项，所有达到该项的序列最终只删方心最近标号。这里的定量差异来自八个正步与四个负步。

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

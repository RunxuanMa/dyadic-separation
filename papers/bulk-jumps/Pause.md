# 副分支研究交接

## 2027-01-01 08:54 UTC　按用户指令暂停

当前状态为暂停。此前各条“研究进行中”均为历史记录。只在 research/bulk-jumps 保存，未合并 main 或 research/honeycomb。恢复前不自动继续。最终目标 $J(n)\to\infty$ 仍未解决，尚未取得任一组九窗必跳。

**已保存的证明和检验。** 从 [OrderedCheckpoint](OrderedCheckpoint.md) 第 39–41 项续读。dfc7348 可不计外部长排横边，941c42c 还可去掉一小批任意短排，360d717 反向用孔边短段消除交替运动。[FastLong (3)–(7)](proofs/FastLong.md) 的完整长排横步和两竖墙隙当前总量为 $O_\gamma(1/m)$，在该估计中只计相对速度超过 $c_\gamma m Z$ 的这些项。两种估计分别适用，不得把各自可以删除的行取并集。两种深窗也仍按各自的孔带和窗口输入处理。早前蜂窝分支的阅读核对见第 16 项，避孔回落见 [NoStraight](proofs/NoStraight.md)，切点反力条件见 [HalfReaction](proofs/HalfReaction.md)，无需重做旧搜索。

**未核验的最后推导。** 按 [DetourAiry](drafts/DetourAiry.md)、[SampledSlants](drafts/SampledSlants.md)、[BlockRows](drafts/BlockRows.md) 顺序阅读。三件均留在 drafts，没有计入 Results。思路是通过绕孔的辅助压力在远带消去横向系数，只用稀疏长排补读速度。若能闭合，每个固定比例的完整排块只需检查一条自选长排。取最小费用后用块平均，目标是让远带横步的相对速度门槛提高到 $c m^2 Z$。此处仍有 $P_0$，包括所有墙、斜步、中央带长排和孔边行，没有同时控制它们的上界。

**恢复时先复核。** 独立检验 Airy 公式的方向、镜面处的正则性、平移半周期与孔宽的严格余量，检查水平墙、竖墙、短排端和角点星系数。复算相隔至多 $M$ 排抽样时平方和只多一个 $M$ 的重数，实际方向误差按 $\sqrt{(1+M)/m}$ 吸收，并检验常数能否在 $M/m$ 之前选好。核对 BlockRows (2) 中先平均后扣间隙及 (6) 的换段。尚无这三篇的专用证书。上述复核通过后再考虑转入 proofs。随后可检验整块同时缺水平接触的情形，尤其是速度集中在少数斜格线并与真实位移跳差重合时，能否兼顾接触秩和同间距全局最优性。未作此断言。

## 2027-01-01 UTC 完整长排的时间尺度

[OrderedCheckpoint 第 41 项](OrderedCheckpoint.md) 已给第二份速度估计。在孔外不计短排横边时，完整长排的相对开隙门槛可取 $c_\gamma m Z$。研究进行中。下一步在完整带试用少量观测排，构造绕孔的辅助平衡支持斜步，分别核对参考平衡和真实方向误差。

## 2027-01-01 UTC 长排横向开隙

研究进行中。[OrderedCheckpoint 第 39 项](OrderedCheckpoint.md) 在两类起始段都能不计孔外长排横边。第 40 项已处理任意一小批短排，在墙边补两条截断斜线。单独改变贴墙斜边系数时，短排端点的竖向常数项一般不能抵消。下一步看短排与长排交替选行及真正分散的开隙。

## 2027-01-01 UTC 增长得分层

研究进行中。[OrderedCheckpoint 第 38 项](OrderedCheckpoint.md) 给出按当前间隙收费的正开隙估计。两类九窗可各自检验至幂次增长的亏损，完整连续通过须支付发散的对数费用。需要新的真实几何限制，特别是单调扩大一组间隙的可能性。没有证明真跳。

## 2027-01-01 UTC 单侧开隙

研究继续，见 [OrderedCheckpoint 第 37 项](OrderedCheckpoint.md)。[OpeningRates (6)](proofs/OpeningRates.md) 不含静力反力、下折次数或水平越界速度，孔边带还要计固定半径内的短弦。[FillStress](proofs/FillStress.md) 给一份严格正且有界的辅助平衡。要继续攻克未接触长度反复打开及变换最优支的问题，避免把间隙瞬时振幅充当路径总变差。目前没有 $J(n)$ 全整数发散证明。

## 2027-01-01 UTC 有限位移与正则运动

按 [OrderedCheckpoint 第 36 项](OrderedCheckpoint.md) 读到 [ProbeWork](proofs/ProbeWork.md)。研究继续。正则层的新估计不适用于跳过的层。接着研究仅用实际间隙的正向打开控制连续损失，核对孔边和四墙。尚无全整数真跳保证。

## 2027-01-01 UTC 同范数九窗的双边换算

研究继续。读 [OrderedCheckpoint 第 35 项](OrderedCheckpoint.md) 及 [TwoSidedNorm](proofs/TwoSidedNorm.md)。已把全墙上界推广到先选孔带的量词。反力积分的 $1/N$ 和得分换算的 $N$ 确实同时出现。接着检验只在正则最优运动上成立的几何条件，不再仅调静力换算系数。全整数发散仍待证。

## 2027-01-01 UTC 孔尖高度的全墙估计

研究进行中。按 [OrderedCheckpoint 第 31–34 项](OrderedCheckpoint.md) 读到 [TipEntry](proofs/TipEntry.md)。正文中 $R=R_7$ 是精确第一重极限，不能把最后的等式直接用于密度一选择，尤其不能换成同范数九窗。当前全整数 $J(n)$ 发散仍未解决。暂不做 Lean。

## 2027-01-01 UTC 完整带研究推进中

先读 [OrderedCheckpoint 第 26–30 项](OrderedCheckpoint.md)。最新的最优性限制为 [HeightTangents](proofs/HeightTangents.md)，反力路径输入为 [SlowTrace](proofs/SlowTrace.md)。下一步检验有斜率的坡和面积零测脊线上的实际接触，勿把面积结论用于任意一条力路。第七宽度上的两种极限见 [HalfRays](proofs/HalfRays.md)。

## 2027-01-01 UTC 斜切点路线推进中

先读 [OrderedCheckpoint 第 25 项](OrderedCheckpoint.md)。最新反力条件以 [HalfReaction](proofs/HalfReaction.md) 为准，内层新方法是 [MeanFlow](proofs/MeanFlow.md)。阈值为任意固定 $\nu>1/2$，尚不能取等号。


优先读 [OrderedCheckpoint 第 21–24 项](OrderedCheckpoint.md)。当前反力指数为任意固定 $\nu>14/25$，以 [SmoothedSections](proofs/SmoothedSections.md) 为准。第 21 项给出与此不同的同一间距增分排除。核验入口见 [certificates/README](certificates/README.md)。未得九窗连续损失的严格缺口。


续接请先读 [OrderedCheckpoint 第 19、20 项](OrderedCheckpoint.md)。新门槛见 [InnerSections](proofs/InnerSections.md)，按实际长排得到的限制见 [RowSlices](proofs/RowSlices.md)。两份证明分别运行 python3 -B certificates/inner_sections.py 和 python3 -B certificates/row_slices.py。

最新详情优先读 [OrderedCheckpoint](OrderedCheckpoint.md) 第 11 项以后。已独立核对蜂窝分支两个指定快照中的本线输入。[NoStraight](proofs/NoStraight.md) 排除避孔直线，[NoReturn](proofs/NoReturn.md) 已在自应力及原上墙力远大于 $m^{2/3}$ 时排除两个切位的正回落。核验 python3 -B certificates/rank_splice.py 和 python3 -B certificates/return_costs.py。还没有九窗连续得分损失的总上界。下文保留更早的不同路线记录。

## 2027-01-01 UTC 继续

[OrderedMarks](proofs/OrderedMarks.md)、[TailMotion](proofs/TailMotion.md)、[TailFlux](proofs/TailFlux.md) 已接起有序传递，核验 python3 -B certificates/tail_motion.py，11473 处内切、18576 种极大值选择和 3000 张名次表。下一步研究 TailFlux (2) 的全取费和实际边界通量。可先试 $U$ 横跨各排单调增加、$v-U$ 沿左上格线不变而沿横排高低交替的模式，若能实现正来源，再分析真实水平平衡是否允许在一段正长度上维持这种模式。内部截断的证明只适用于符号穿零，勿直接用于全取。


[RankTails](proofs/RankTails.md) 在六臂全非零时处理任意同侧末段，核验 OPENBLAS_NUM_THREADS=1 python3 -B certificates/rank_tails.py，1447 张有理对偶证书，含 898 次换轴。向前看用逐排截力与功的平衡处理这种有号累计量在非原子部分的导数。要检查末段全取时与在内部极大时的区别。

## 2026-12-31 UTC 再次恢复

[OpenSide](proofs/OpenSide.md) 与 [SplitTurn](proofs/SplitTurn.md) 证明单侧为空时的无费比较，并在有右臂时实现单轴费用。核验 OPENBLAS_NUM_THREADS=1 python3 -B certificates/open_side.py，798 张有限对偶证书，其中 149 张无右臂，另有 4 张精确格网。下一步处理左上出口向右移动时越过右上出口的困难，保留水平臂。务必保留转轴的自由。

[OuterTracks](proofs/OuterTracks.md) 已完成任意水平外端下的重接，[OuterTransfer](proofs/OuterTransfer.md) 得到两条上行臂的外侧正部和式，均在内区，没有小错配限制。核验 python3 -B certificates/outer_tracks.py 及 OPENBLAS_NUM_THREADS=1 python3 -B certificates/outer_transfer.py。接下来尝试把两个上行方向都推向右侧，使每个入口与其沿线的同侧阈值比较。另一种思路是旋转 (1) 合计，处理收支时的换侧。无跳机制与真跳的分离尚未完成。

[ArmExtension](proofs/ArmExtension.md)、[TwoAxis](proofs/TwoAxis.md) 已把重接接回实际平衡。核验 python3 -B certificates/two_axis.py，不调用重接算法。缺任一轴的交叉点已可从传播费用中删去。下一步集中在有第三轴向外臂时，对另两种上行投影作总比较。全整数真跳仍未解决。

[TrackSwitch](proofs/TrackSwitch.md) 已证有限两轴重接，核验 python3 -B certificates/track_switch.py。下一步要保证把实际截臂沿原直线延到统一读数口时代价可忽略，再在缩放后的真实交叉区上用 (6)。三轴外臂未处理。


[SideChords](proofs/SideChords.md) 和 [AxisFlux](proofs/AxisFlux.md) 已把内区的功差接成可数直线上的通量。核验 python3 -B certificates/side_chords.py。下一步研究各线超出量的有向传播能否形成循环，特别看支撑的极端点与两轴和式。尚未排除中央开带中的全部正功或真实全局无跳。


[StarShift](proofs/StarShift.md)、[StarBudget](proofs/StarBudget.md) 得到同一平衡内三向正负超出量的原子总预算。核验 OPENBLAS_NUM_THREADS=1 STAR_TESTS=700 python3 -B certificates/star_budget.py，2100 个一阶有限网，634 个有正项。下一步将 (3) 接入 LocalChords 和 StrainPower 的连续部分，或检查上行两组能否得到更强的单向传递。先看是否可以通过标记和角向投影排除原子费用。这里的原子指宏观功，实际接触功无点质量。


[StarTrace](proofs/StarTrace.md) 及 [StarMarks](proofs/StarMarks.md) 已把内点交叉区接回原线，六条线外的质量是 $o(r)$。投影分布有单侧极限，守恒一阶矩。核验 python3 -B certificates/star_trace.py。下一步用各晶向平移作交叉点比较，尝试改善一阶矩的符号。


[RowFilters](proofs/RowFilters.md) 和 [FanTransfer](proofs/FanTransfer.md) 给实际受力集中点两种斜投影的局部传递，核验 python3 -B certificates/row_filters.py。关键是沿同排滑动 min 和 max 处理两个投影，第三向负变差不增。下一步试将 $gR$ 误差局部化到真正的尖峰，或改进所用极值以配合 LocalChords。

[LoadQuantiles](proofs/LoadQuantiles.md)、[LocalChords](proofs/LocalChords.md) 已给任意三晶向的局部不等式，核验 python3 -B certificates/load_quantiles.py。下一步研究原子传力。以前的 [LoadedGap](proofs/LoadedGap.md) 水平反射即为真实局部原子的例子，勿再搜同一菱形。

[ChordBalance](proofs/ChordBalance.md)、[DiffuseWings](proofs/DiffuseWings.md) 完成草稿最后的功估计，核验 python3 -B certificates/chord_balance.py。现在无需无移动开口，法向力无原子即可；下一步研究空间原子两侧的水平荷载与投影比较。只在 $|t|<D$ 的一翼，未证明真跳。

从 7de3fb9 继续。[ChordSigns](proofs/ChordSigns.md) 核验弦内延拓，修正 (c)，核验 python3 -B certificates/chord_signs.py。下步完成横向功的插值比较。

## 2026-12-31 UTC 暂停

已按用户要求暂停。只在 research/bulk-jumps 工作，最近完整研究提交为 5fa224d。未修改 main，未做 Lean。暂停提交只保存交接和一份新草稿。

**尚未证明** $J(n)\to\infty$，也没有证明同范数三窗或九窗至少一窗真跳。下次恢复先读本节，不要把下方旧的恢复记录当作新的执行指令。

* 真实平衡方面，先读 [TwoTails](proofs/TwoTails.md)、[RowMoment](proofs/RowMoment.md)、[WingRelay](proofs/WingRelay.md)。截力有密度时正横功须有 $4\beta\int_{\{p>0\}}J>1$，这里 $J$ 是两迹竖移差。接着读 [ClippedMoment](proofs/ClippedMoment.md)、[WingSweep](proofs/WingSweep.md)、[UnequalCuts](proofs/UnequalCuts.md)。最后一篇专门说明何时可以处理集中力。WingSweep §4 的二维局部例子只有分离，不能解释为全局无跳。
* 最后推导保存在 [TimeChords](drafts/TimeChords.md)，**未核验**。恢复时最优先检查 (a)–(b) 的斜路重排和中间读数延拓，再检查 (d) 的剩余能否用真实水平平衡支付。目标是处理在极薄带内许多不同格排的横向开口扫过正长度的情形，不预设可以去掉所有假设。
* 得分比较另见 [WallRoutes](proofs/WallRoutes.md)、[WingDiamond](proofs/WingDiamond.md)。注意比较网的能量有退让，沿近墙路的是投影增量，尚未把它当作真实受力。
* 单窗斜切点仍保留 [SlantRecords](proofs/SlantRecords.md) 的条件性 $m^{2/3}$ 界。备用思路是按可达集实际面积重查 CollarStress、TangentCuts，另查 SlantRecords (3) 在外翼逐排最大值的损失。三窗的真实同间距比较先看 [ArcThreshold](proofs/ArcThreshold.md) 及 [MatchedSteps](proofs/MatchedSteps.md)。继续区分 $1.29$ 与第七宽度约 $1.32006$ 的输入。

暂停前在本目录复跑 python3 -B certificates/ 下的 slant_records.py、wall_routes.py、two_tails.py、wing_relay.py、clipped_moment.py、unequal_cuts.py，全部通过。程序核对的是有限格、符号、幂次或常数，不验证整个极限论证。wall_routes.py 的 violations 是刻意产生的不可缩小路线计数。

## 2026-12-31 UTC 恢复

### 最近进展

[UnequalCuts](proofs/UnequalCuts.md) 完成用一厚一薄两次切口处理奇异部分，核验 python3 -B certificates/unequal_cuts.py。[TwoTails §2](proofs/TwoTails.md) 已改用最近排隙配对及实际路径转送，避免把弱收敛用到同步收缩分割。下一步继续处理在薄带内横向扫过一段的开口。

[ClippedMoment](proofs/ClippedMoment.md)、[WingSweep](proofs/WingSweep.md) 以右向几何平均和路径上的阈值比较，在无横段扫动及绝对连续的截力下去掉了对 $G$ 的上界。核验 python3 -B certificates/clipped_moment.py。几何平均的有向递推是关键。继续研究开口扫动时对齐问题，也要保留有原子的竖力。没有把正功的必要条件当作全局真跳。

[RowMoment](proofs/RowMoment.md)、[WingRelay](proofs/WingRelay.md) 已合计可数多排，核验 python3 -B certificates/wing_relay.py。下步用超出两端横移迹的正部乘横荷载，尝试沿翼的横坐标积分以去掉 $\beta$ 限制。重点检查可能越来越多的正部换号。

[TwoTails](proofs/TwoTails.md) 已完成贴排截口和上下各付一份功，核验 python3 -B certificates/two_tails.py。下一步在一排中途断开，得到荷载乘横移差的逐列界，研究多次接力。

[WallRoutes](proofs/WallRoutes.md)、[WingDiamond](proofs/WingDiamond.md) 已把正量横功归到近墙口对，注意所查是 CapTrace 比较场。核验 python3 -B certificates/wall_routes.py。先看能否消掉很小的反序或用上下口可见的投影变化定位之。上次斜切点法向厚度的路线仍保留。

[RayWings](proofs/RayWings.md)、[RecordRows](proofs/RecordRows.md)、[SlantRecords](proofs/SlantRecords.md) 将过高入射下的上墙反力上界降到 $C m^{2/3}$。核验 python3 -B certificates/slant_records.py。临界两项的对数用高度、厚度双分组消去。下步按法向厚度对孔边可达集重新核算。对无转步无超额的路径仍需另作全局比较。

[RayWidth](proofs/RayWidth.md) 不要求体力幂次衰减，[RaySwitches](proofs/RaySwitches.md) 对 $M=O(m^{-\nu})$ 任意 $0<\nu\le3/8$ 给移动截排比较，在 $3/8$ 取得中段半整数为零。核验 python3 -B certificates/ray_switches.py。[RayLabels](proofs/RayLabels.md) 已解决中段同排。下一步先对正曲率留出净距的两翼和偏高的链计功。遇盘的排可按排号单独排除其两端的转步。再查坏夹层侧移是否真要用整段截力。$1.29$ 不代入第七宽度的出射高度。

[WingTraces](proofs/WingTraces.md) 在每条中央断排翼上比较了全部路径与真实口力，得到 (1)–(3)。核验 python3 -B certificates/wing_traces.py。$\Lambda_s$ 上的原子无需固定排差的横移连续性。后续检查真实最优者在两侧投影都穿通完整带的范围能否有横移，保留切点处可能的传力。

[LinePower](proofs/LinePower.md)、[StrainPower](proofs/StrainPower.md) 已在中央开带合计三个方向所有受力线，核验 python3 -B certificates/strain_power.py。下一步比较光滑化和原口读数，特别是只有斜步的原子路径，尝试去掉对孔外宏观横移的限制。尚未得到真跳下界。

[CentralCut](proofs/CentralCut.md) 完成任意错配的中央薄带有符号读数下界，核验 python3 -B certificates/central_cut.py。关键是横步联合选排、跨长排距循环比较、只保留最大横步的反向比较。还没有把中央以外的功合计或转成真跳下界。

[SlantLayers](proofs/SlantLayers.md) 与 [SlantPairs](proofs/SlantPairs.md) 用相邻斜链的合计把超额反力界降到 $m^{3/4}\log^3(2m)$。核验 python3 -B certificates/slant_pairs.py。后续要避开以大框截力乘整个入射宽度的损失。只适用于超额入射，尚未强迫真跳。

[RayColumns](proofs/RayColumns.md) 及 [RayBundle](proofs/RayBundle.md) 完成超额入射的整排化、三次方高度和及 $m^{19/20}\log^5(2m)$ 上墙力界。核验 python3 -B certificates/ray_bundle.py。下一步将相邻链之间的传力也计入，需处理开口夹层的流入和力路的侧移。第七宽度的远墙比数值不用于 $1.29$。

[ArcThreshold](proofs/ArcThreshold.md)、[MatchedSteps](proofs/MatchedSteps.md) 已完成共同势的裁格、三窗真实台阶的必有接触及其可行移植。核验 python3 -B certificates/matched_steps.py。继续把只需检验跨界方向的截力界用于可能有缺陷的集合。注意接近切点的弧上有大量可互换片并不要求传大力的轨道落在其中。

[StepSeams](proofs/StepSeams.md)、[ArcPower](proofs/ArcPower.md) 把定厚小量推广到幂次厚度和幂次节省。用 $W(\kappa H)\le C(W(C_3 H)-W(\kappa H)+m^{9/10})$ 迭代。下一步以最低实际势统一约束各弧的最后格位，并研究哪些传力能困在剩余的稀疏例外点。仍未增得真跳。

[SeamTerms](proofs/SeamTerms.md)、[ArcLift](proofs/ArcLift.md) 及 [ArcOrder](proofs/ArcOrder.md) 已将公共格的低阶总误差推到固定小弧的最后各排。继续查 TwoLines 消去接缝选排的对数、恢复有幂次的厚度，以及经验势最低值的统一裁格。孔尖集中荷载仍可能。

[TiltTransport](proofs/TiltTransport.md) 已去掉角度乘直径的限制，绝对配距和可由纵深收益控制。证明链 [LocalFlux](proofs/LocalFlux.md) → [FreeLayers](proofs/FreeLayers.md) → [ConeDepth](proofs/ConeDepth.md)。核验 python3 -B certificates/tilt_transport.py。接下来着重于接回的费用和把阻挡与受力相连。没有新增真跳下界。

[DepthError](proofs/DepthError.md) 已完成任意亏损的双向配对。[ReachScale](proofs/ReachScale.md) 改进阻挡扩张尺度。继续研究能否去掉力方向偏角乘直径的限制，及离格量如何约束真实传力。

[BlockedDepth](proofs/BlockedDepth.md) 和 [ReachReset](proofs/ReachReset.md) 去掉三边匹配，取得幂次必要扩张。尝试将只阻挡补位的点与必须传力的实际接触相连，及把小亏损稳定性扩为任意亏损的加权位移界。已知逐个原点就近重心分配不可行。

[CapPotential](proofs/CapPotential.md) 已在真实有限点数上将固定层数的比较宽度提高到 $c\sqrt m$。接下来去掉梯形轮廓，研究任意近邻分量挡住的格位。

由 [DepthStability](proofs/DepthStability.md) 得 [CapReset](proofs/CapReset.md) 在受方原物理间距排除梯形内任意非格接触的充分条件，未给出所有高压点的所需外圈。继续改进第一次配对费用，争取宽至小常数乘根号网格边长。

[FreeRamp](proofs/FreeRamp.md) 已去掉锚的假设，还有底排稳定性。代码与 RampPacking 共用，全部 22 项通过。按任意方向切开真实最优者后，可以比较半条带的分数。放回候选点时仍须控制分离。

[RampPacking](proofs/RampPacking.md) 已完成整锚排任意层上界及边长余项。复核命令在 §7。下一步把精确加权堆积用于实际三窗自由边，处理侧边、锚的不齐、实际势和点数。没有由此断定真跳。

[TwoSlantReset](proofs/TwoSlantReset.md) 完成同一边长的斜向接回得分判据。新路线 [MedianCut](proofs/MedianCut.md) 的末排和三角形中点计数已证，尝试覆盖任意层及非晶格。仍在分别研究 $1.29$ 三窗和第七宽度的压力。

[FrontLevels (2)、(6)](proofs/FrontLevels.md) 处理第七宽度双前沿的逐高度流量及孤立重压，保留多个重排接力和单排大量往返的问题。继续以真实三窗为主，另查完整排的制约。

先查 [SlantFan](proofs/SlantFan.md) 和 [NormalWork](proofs/NormalWork.md)。实际 $n$ 点数据上的内部力可以很大，单向内移的折块若接到整体却不能供给过量的斜切功。研究反向供力、错排中继以及远墙比接近一时的传力。

[WindowClipping](proofs/WindowClipping.md) 给出两供方同时移植的构造及严格断开接缝时的上下界。可逼近但不是最优，不能传递原荷载。

新查 [FiniteRepairs](proofs/FiniteRepairs.md) 和 [BentPatches](proofs/BentPatches.md)。完成三网分别对齐后的曲率费用，直接搬整块在实际得分上有负项。尚不能用以排除三窗同时连续。继续查只搬局部接触与密侧重新剪裁。

[RayTransfer](proofs/RayTransfer.md) 和 [RayLoss](proofs/RayLoss.md) 已完成斜切线上过量墙功的必要弯曲下界及自应力的排除，另补正 GrazingPorts §2。仅后一个应用限定 $R_7$ 近旁。按新指示转向同范数三网真实局部替换，保留九网和单窗压力。

先查 [NormWork](proofs/NormWork.md) 的同范数多窗积分及斜切力原子，固定 $n$、先定孔带再选算术网格，系数不依赖 $G$。证明使用 [StableRoof](proofs/StableRoof.md)、[DelayedWaves](proofs/DelayedWaves.md)、[PairedRows](proofs/PairedRows.md) 和 [ForwardWork](proofs/ForwardWork.md)。后面三篇也适用于 $1.29$。该处另有 [StrictTables (2)](proofs/StrictTables.md) 缩小了中央截力支撑。继续考察切点和缺陷如何承担实际高压，尚无新增的真跳下界。

### 上一阶段

先查 [AllTips](proofs/AllTips.md) 和 [NineGrids](proofs/NineGrids.md)。每组无跳窗的上墙大反力在共同的绝大部分相对层上已同时强迫。然后读 [MovingRows](proofs/MovingRows.md)、[FrontBalance](proofs/FrontBalance.md)、[CentralRoof](proofs/CentralRoof.md)、[PowerTables](proofs/PowerTables.md)、[SevenRecovery](proofs/SevenRecovery.md)。第七精确半宽 $R_7$ 能量约 $1.32006$，和零孔极限有别。下一步尝试把接表后的最优高度用于固定邻域的真实力，并检查如何排除临界构型之外的连续失分。没有证明 $J(n)$ 的新下界。

### 早先进度（按研究顺序）


已在 8eb436f 的干净副分支恢复，主分支仅作只读比对。目标仍是全部整数的 $J(n)\to\infty$，优先研究同一 $n$ 的多个第一深窗。先读 [共同得分层](proofs/CommonLayers.md)。其中 (5) 同时对齐无跳窗，定理 3 将有界跳数反例转成同一子列、至多有限个参数例外。未证明几何矛盾。仍暂缓 Lean 及相邻删点。

[ConeRepair (1)–(2)](proofs/ConeRepair.md) 已解除实际修补的 $mg\le.51$ 上限。证明中特别保留 (11) 的删排选择，不能只以 $O(m^q)$ 乘 $m^{-q}$ 得小量。下一步核对前段保分修补和同一个点数的多个窗口。

上述前段比较和多窗求和已在 [PowerLayers](proofs/PowerLayers.md) 完成。区分 (1) 的每个点数和 (2) 的密度一。后者的孔外完整可接 [TipBalance](proofs/TipBalance.md)，不把 ForcedFlow 的小错配数值常数直接照搬。接下来检查局部功界和上墙压力。

[EighthCut](proofs/EighthCut.md) 给出新压力界。使用 (8) 的高压结论时，局部费用合计按 $m^{-1-\eta}Y$ 计。逐点窗宽与体力项尚差 $1/72$。

反向平台及用户提出的单向交换率见 [FrontTrades](proofs/FrontTrades.md)。[OpenPatch](proofs/OpenPatch.md) 的孔外圆可在紧孔子带内整批固定，两个可能轴序均可使用。关键是先按 CapBlocks 平移，再给每个非零块小膨胀。高分竞争者的上界用圆内光滑试移。没有证明平台一定存在。

[ScalarBridges](proofs/ScalarBridges.md) 回答压力标量反例部分。模型严格保留窗端所用的迹和宽度，但没有构型实现，不是无跳证据。

[SinglePort](proofs/SinglePort.md) + [SeparatedBands](proofs/SeparatedBands.md) 在每个充分大点数的多窗首单位内，把小上墙反力和高压并存归约到多组相互分开的接触障碍。已按实际体力、贴墙符号和零荷载边核对。继续看能否结合 SignedPorts 与 EighthCut 的夹层和排除这些情形。

已保存 ColumnCollapse、SignedShort、DoubleTurns 和 SparseGaps。中等厚度整层须用两个转点，端斜线另付局部平方和，不能把整条斜线的误差都除以层高。下一步接到第一深窗的环带截力和最内区。

[InnerGate](proofs/InnerGate.md) 已接到第一深窗，用 WiderStart 的偏心截线。在“整宽功传给局部”时保留 (16) 的正部方向。短层体力单用 ReverseHeights，不能改用端链振幅。下一步优先攻 (17) 的最内乘积，或独立改善同点数开窗宽度。

[SameTransfer](proofs/SameTransfer.md) 已闭合同点数的保分换网，[AllClean](proofs/AllClean.md) 已给每个整数的外部完整性。注意第 4 节的 $N$ 补偿以及 [CollarScale](proofs/CollarScale.md) 中 $\log^3$ 倍的层。有限核对见 [cap_trace.py](certificates/cap_trace.py)。下一步在相同 $n$ 下继续攻 $1/9$ 与 $1/8$ 的间隔及大反力。

[AllWings](proofs/AllWings.md) 已将两翼积分预算移到所有点数，推论 2 只移植 ForcedFlow 的力和路径部分。继续检验整链最小流以外的余力在大 $mg$ 下能否支付正量的功。

[EmptyColumns (7)](proofs/EmptyColumns.md) 限制大上墙力时中央截线的力支撑，适用于任意固定 $mg$ 正紧带。用 [整格核对](certificates/empty_columns.py)。已收到用户九窗口方案，开始核对同范数组与孔尖见证。

[NineGrids](proofs/NineGrids.md) 复核了用户的同点数九窗构造，并推广到同范数、同余类的任意固定长度及任意三个编号。注意 $\lambda,\mu$ 一般不相等。正在用实际贯穿链比较红色三窗。

[OrderedPower (1)](proofs/OrderedPower.md) 给出了按高度的非负配给。可用实际最小横流、右墙力或按序分到孔尖障碍的量，最后一种的相对误差为 $O(m^{-1/10000})$。前缀估计不产生跨带的实际接触路径。

[ChainComparison](proofs/ChainComparison.md) 已核完用户方案的链长检验。三窗权重消不掉实际受力排的高度，(5) 是保留高度后的下界。第 4 节模型中各水平链真实接触且受独立外载，缺开带平衡，所有标量导数残差仍可同时为零。下一步回到孔尖的实际竖力传递。不再只拼总排数。

[InsideCuts](proofs/InsideCuts.md) 把内截力移到 $b\asymp m^{-.136}$，上界仍用 $m^{-.127}$。新 [SideSag (1)–(3)](proofs/SideSag.md) 用真实最小流、截断高度平衡和双斜线取得朝孔的有符号下陷。最外可用尺度有 $m^{-7/375}$ 除对数的一阶代价。只能作为位移证书。下一步攻如何用实际可行的有利比较收回这笔量，或利用 (7) 的压力顺序。

[SlantSwap 定理 1](proofs/SlantSwap.md) 已把普通高度翼段的格位一致可积条件换成一条更弱的条件。左墙或横移跳点之外的集中竖力可由换序处理。还需消去大 $mg$ 的尾差项 (10)，以及处理墙和跳点两类原子。

[RowLevels (5)–(9)](proofs/RowLevels.md) 用同一段内横步支付横移水平集的不利力差，已解除上一段的大错配限制。仍有横移跳点和墙的可能。下一条思路是用 $v+u-1,v-u$ 两个投影给外侧截面上的斜边功定号，检查与孔尖整排余力的交接。

[SeventhRadius](proofs/SeventhRadius.md) 和 [SeventhForce](proofs/SeventhForce.md) 在 $R_7=T-2/7$ 及其右侧一小段做完了 EmptyColumns (4)，任意 $mg$ 正紧带，能量约 $1.32006$。下一步检查 SlitCapacity 价格达到等号时每列的高度区间，寻找迫使极限场分侧恒定的刚性。仍需保留 $1.29$ 窗及两尖方向。

[SeamSplit](proofs/SeamSplit.md) 和 [OuterShare (1)](proofs/OuterShare.md) 已取得真实切口的左右分流。高上墙力必须伴随可比的远侧墙功，两侧都可在 $R_7$ 附近使用。下一步继续核对饱和的步长种类、排列方向和实际传力。

[TwoFronts](proofs/TwoFronts.md) 在 $R_7$ 给每表终段的唯一排高，四分之一时间双界反向移动。首段允许不同的七步组合。接下来试将按缝及按排两份极限计数用于 $1.29$，尤其是共同零列是否迫使额外的转向。

[ShallowPower](proofs/ShallowPower.md) 已分离横纵尺度，高度组达到 $m^{.700}$，横宽不改。红色见证先取 $\omega\le\nu-.110$。下一步要从真实接触或两个端口的同向量测中消掉 $m^{.008}$ 的余量。

[FallingCut](proofs/FallingCut.md) 已证明在任一实际高分最优者上开一次水平缝的成本。后续思路是把一条贯穿链以下直至自由边的部分重新铺满。采用向下扩张的斜界避免外侧相邻排干涉，不要求给开缝运动作小步插值。

重铺已在 [TipRefill](proofs/TipRefill.md) 完成，只留最上链，向下铺至自由边。远侧补删点数时保留 $r^2/m^2$，二次项需作局部搬运。[LowPower](proofs/LowPower.md) 已排除 $C m^{.525}$ 以下的正功。现在优先解决中间厚度，注意外侧半径费用和接缝费用必须一起控制。

[MiddlePower](proofs/MiddlePower.md) 已在 $Y\le C m^{.890}P_*$ 的假设下消掉全部孔尖供功。关键为按每带高度停止拟合，不能在均方根误差大时直接作相交区的角度比较。中间带不用 $B^2\le R$，而保留 $B^2 Z'$。下一步放宽至 $Y\le m^{1-\beta}P_*$ 任意固定 $\beta>0$，优先在 InnerGate (9) 的第一根号项替换功界。

[AllPressure](proofs/AllPressure.md) 和 [AllTips](proofs/AllTips.md) 又完成了上项，适用于每个点数的首段。可在所有九窗同时要求 (4)，并取趋零的共同相对得分层。接下来应在 $B_y=1$ 归一化下处理 $M=O(m^{-\nu})$, $X=O(m)$ 的蓝色情形。读 AllWings、EmptyColumns、RowLevels 及 TwoFronts。区分上墙流穿过固定孔外完整带和进入内端的形态。仍未证明真跳。

## 2026-12-30 UTC 暂停

按用户要求暂停，等待明确恢复。分支为 `research/bulk-jumps`。最近完整证明提交为 `48ec95d`。以下为恢复入口，后面各节保留历史。

**结论边界**　固定正孔、$E\approx1.29$ 第一深窗的有限点数全局真跳仍未解决。未证明该窗无跳，未提高 $J(n)$ 下界。保留 [WindowSum](proofs/WindowSum.md) 的严格开窗端点和 [ForcedFlow (3)](proofs/ForcedFlow.md) 的截断。不得把剔除某一种负功机制当成排除所有连续下降。继续暂缓相邻点数和 Lean。

**先读的三个证明**

1. [StripAnchors](proofs/StripAnchors.md) 给三排外锚的精确边长延拓判据、最小割和正功反例。只查锚点对会漏掉两条紧路之间的连接边。
2. [StripRank](proofs/StripRank.md) 用接触行满秩和三点得分变分排除窄带例。带外至少 $c/h$ 个点，不能由此下界荷载。
3. [RisingBlockers](proofs/RisingBlockers.md) 在切点邻域对全局最优者作有限单点移动。先在未裁切的图上用 $1+10^3h^{2/3}$ 邻接合并非锚点，外锚仅由实际接触定义。三排外锚时不论分量多厚均能接回。仍需处理 (7) 的不利体力和多排情形。辅助邻接不进入实际平衡。

**后续入口**　[DeepProjection (11)](proofs/DeepProjection.md) 留下很小但严格正的投影误差区间。[GraphCurvature 草案](drafts/GraphCurvature.md) 暂存用电导下界转角的计算，未独立复核。可与 [CappedCapacity](proofs/CappedCapacity.md)、[PressureDrift](proofs/PressureDrift.md) 作有限得分比较。若返回斜切口，先看 [TallCuts](proofs/TallCuts.md) 与 [BendingLoss §4](proofs/BendingLoss.md)，内段已控制，远处短缺陷段的斜率平方乘盘宽仍未降到 $o(g)$。另有 [RowRelay](proofs/RowRelay.md) 的跨排传力或荷载集中选项。


## 2026-12-29 UTC 恢复

在 a72f171 上恢复深窗研究。已逐项核对主线论文 VII（4615e3d），同步 Inputs、PinnedStrip、ForcedStrip、RootTurns 和 FrontCost 五份证明。首长排的例外用两个不同前驱和前 N 层正部吸收，分位数保留等高层。重跑主线 audit.py 和本分支 opening.py 通过。下文暂停记录保留作历史参考。当前任务仅限固定正中央孔的第一层深窗，暂缓相邻点数和 Lean。

[GrowingFace](proofs/GrowingFace.md) 已完成侧块嵌套和推论 (9)–(10)。关键改动是从薄带平均竖力选逐层起点，保留实际局部水平荷载并作有界重叠求和。旧草案仅作历史记录。下一缺口是实际得分平衡的起始项、体力和上墙反力。

[CollarStress](proofs/CollarStress.md) 以薄带内力矩控制重新归一化的局部传力。[StartingCuts](proofs/StartingCuts.md) 用两族斜截线付清 GrowingFace 的起始项。两者均允许实际体力，控制对象分别是法向接近晶向的管内应力迹及孔顶以下薄带的平均竖力。

[SignedPorts](proofs/SignedPorts.md) 完成坏夹层内侧端口的有符号求和。保留部分原来的 $\sqrt{YZ}$ 改由 $Z+H_*Y$ 和局部体力控制。还需合并可变半径的侧区、外侧端口及体力余项。

[PowerPressure](proofs/PowerPressure.md) 已合并 [MovingDisks](proofs/MovingDisks.md)、[ExteriorMesh](proofs/ExteriorMesh.md) 和上述孔尖结果，得到实际得分梯度的幂次压力界。有限指数和箱计数核验通过。对上墙力有界的第一单位损失，仍需把 $m^{1/3+\epsilon}$ 的余量降到现有窗宽能支付的尺度。

[RowIslands](proofs/RowIslands.md) 与 [RowRepair](proofs/RowRepair.md) 避免在同一网格上重新放大表。以实际完整段为单位修补长短排和斜步，保留同一 $m,k,n$。由 [PowerWindow](proofs/PowerWindow.md)，$c_0\le mg\le.51$ 下可将首次 $m^{1/1000}$ 量级亏损的窗宽做到 $O(m^{-1/10})$。这里专门在原开窗内再取严格子窗，端跳不混入。下一目标是把孔尖压力降至此门槛，并分析上墙反力。

[ClampedCuts](proofs/ClampedCuts.md)、[SlidingPorts](proofs/SlidingPorts.md) 和 [ShellPressure](proofs/ShellPressure.md) 已将有界上墙力下的正则压力指数从 $4/3$ 降至 $5/4$，仍允许承担幂次窄窗的连续损失。下一步关注例外圆盘涉及的配对、无例外处的转向费用及更窄的修补时间。

[ShiftWindow](proofs/ShiftWindow.md) 对整带平移 $r_m\asymp m^{2-\gamma}$ 个点数后相消，得到平均能量窗宽 $O(m^{-\gamma})$，任意固定 $\gamma<1/6$。无需相信门槛随点数单调。关键是空间余量 $\delta$ 与时间余量 $\delta^2$ 分开，末排在原孔边之外，但在目标孔上有充足空间启用中带。

[FirstUnit](proofs/FirstUnit.md) 已闭合有界亏损、有界上墙力时的连续损失上界，并允许 $B_y\le m^{1/18-\eta}$。适用于 $c_0\le mg\le.51$ 的整带点数平均。关键是上墙力阈值仅在首单位的正则损失测度上需要，并允许密度零的例外。新工具为 SmallCuts 的偏心起始带、GapSquares 的三个端排差值及 BrokenPorts 中对所有盘同时选取排箱截线。低上墙力单独造成的孔尖集中已不够。下一步研究持续的大上墙力是否与最优性相容。

[TangentCuts](proofs/TangentCuts.md) 改为对接触行程去重后按投影覆盖，故到达深度最大的部分只收费很短的弧。在四个斜切点转轴利用中央带的局部迹，按高度逐次缩短截段，法向截力降到 $O(M\sqrt{d/m}+d^{1/4}m^{-5/4}L Y)$。下一步查沿切线弯折的功，特别是法向力反复经不同排传递的可能。已只读核对主线 4615e3d 后至 e4e5118 的进展，主线在研究近满网有限表的压力及面内整数平移。

[RecordWork](proofs/RecordWork.md) 与 [LevelWork](proofs/LevelWork.md) 已给出四个斜切点处除少数标号线外的切向功界。在两类斜线坐标上对每个高度用指定起点的前后极值，再把两套测试取交并。这个办法避免被排内其他峰遮住。余下三类例外为两向遇盘斜条、排横移最大函数过大的高度及更小尺度的区域。少量标号线不能直接作为小荷载处理。

[MarkedWork](proofs/MarkedWork.md) 在完整接触排同时改写两投影，给出保留每个标号的精确延拓和其余接触的水平测试功非负性。[WallThreshold](proofs/WallThreshold.md) 将实际压力中 $Y$ 的系数降到 $m^{1+\epsilon}$，无跳时首单位的上墙力门槛升至 $m^{1/6-\eta}$。主线只读核对至 8b832ff，仍在做近满网的价格和极限压力。继续研究例外线，尤其是许多中途断开的排能否汇集足量反力。

[TangentPaths](proofs/TangentPaths.md) 对实际切向力按路径计，给出不完整例外排的流量排除和完整例外排穿盘后的整数步数。注意即使删除的流量很小，其功也未必小。

[FaceLines](proofs/FaceLines.md) 利用凸面两端的干净短段夹住中间全部斜率，并把固定空截线旋转到四个斜切点。这里只能用自应力，正则得分梯度下仍需另行分析。

[ReversePaths](proofs/ReversePaths.md) 给反向墙与路径对偶。[ReverseHeights](proofs/ReverseHeights.md) 给有限凸优化和二值路径判据。原点到最近格点总误差为 $O(m)$，但不能据此假定全图可保格。主线只读核对到 bb103bc，关注近满网的排高表价格及有限模型连续部分。

[ExplicitHole](proofs/ExplicitHole.md) 给第一层直接使用表数值所需的显式正孔范围。此前 CapOpening 推论 2 只处理充分大的偶数轮次。

[DeepPath](proofs/DeepPath.md) 已闭合竞争者的连续开启。先看 [RowSweep](proofs/RowSweep.md) 如何用一排临时高点支付整个接缝，再看 [TwoBridges](proofs/TwoBridges.md) 的偶数排延迟、[CapMotion](proofs/CapMotion.md) 的实际切向接触。候选路径的损失在固定窗里达到全局下降量级，但在分界以前已经严重落后。未拿它代替最优值。

[ConeAverage](proofs/ConeAverage.md)、[SlipCost](proofs/SlipCost.md) 和 [SharpSlip](proofs/SharpSlip.md) 完成六个支撑方向上的局部费用比较。在左右均归零的切向排中，用 Pólya 罐平均误差后，同时取下一排增量和一段排的平均增量。由此下界是逐排缩短的平方根价格，两个弯折的连续构造达到最低首项。要接入深窗还需把局部缩短和整条路径的净端点要求相连。只读核对主线至 bfdc297，主线已做墙上切点与角面同步取整。

[FoldPrice](proofs/FoldPrice.md) 给窄带的整数费用，[FoldArray](proofs/FoldArray.md) 在固定次临界间距及外加净缩短要求下达到最低首项。关键技术为 [ConeRows](proofs/ConeRows.md) 的区间命中比较和两端归零的精确变差。窄带内部许多弯折对在最后一排后汇成平台，平台向内持续的费用不能略去。下一步研究中带两斜线的贴现和反向实现。

[RayBudget](proofs/RayBudget.md)、[EndPaths](proofs/EndPaths.md) 与 [PriceLower](proofs/PriceLower.md) 不要求指定端点，先固定能量后给出越过第一分界的全局亏损幂次下界。斜转点在短排时的聚合错误由两列奇偶配对避免。近墙改用两个转点，费用由完整的长排预算支付。

[MovableRays](proofs/MovableRays.md) 允许更换中段斜线。[TurnPrice](proofs/TurnPrice.md) 用同一奇偶族及峰值费用的次可加性，完全吸收窄带中转向时借用的水平费用。反向见 [PaidBridge](proofs/PaidBridge.md) 和 [EndOpening](proofs/EndOpening.md)。已读主线至 ebf7d94，其近满排程序把切点两端的实际配对误差压到一个网格步，并允许用非最低分配作补偿。固定正孔第一深窗的真跳仍未决定。

[MirrorAngles](proofs/MirrorAngles.md)、[ArcSupport](proofs/ArcSupport.md)、[RhombusCone](proofs/RhombusCone.md) 给出刚核的墙面限制及一个两腰固定的严格正压力例子。[TwoPeriods](proofs/TwoPeriods.md)、[AngleBudget](proofs/AngleBudget.md) 及 [RegularAngles](proofs/RegularAngles.md) 把两墙距消元用于正则最优分支。横穿只按同一角度数据的隐式根计费，切换很多次不另收费。仍缺不依赖长图路径的局部速度界和真实方程大小的控制。

[WeightedKorn](proofs/WeightedKorn.md) 已去掉路径假设。用经验孔外覆盖和三点拟合构造速度场，以外法向选远端锚点，得孔边一次距离权的积分。刚体速度不改变任何得分项。截墙胞元的共边片路允许只看平方间隙相对变化。[GapIntegral](proofs/GapIntegral.md) 的积分因子只作用在实际正则集，[LocalPoles](proofs/LocalPoles.md) 用复对数像的覆盖圆控制任意一份隐式方程。下一步是跨点数计例外能量和处理不受低次方程控制的间隙。未判定真跳。

[ThresholdMotion](proofs/ThresholdMotion.md) 已将两接头移到源孔和目标孔支撑值的较小者以内，得到真实门槛的双向模估计。[ManyGaps](proofs/ManyGaps.md) 在一段固定正孔上跨点数排除低次间隙方程族独力支付全部损失。只读核对主线至 dcd7653，主线通过真实接触乘子选共同截口，研究极限压力饱和时受力排和阶梯形的有限性。下一缺口是有限网实际可动方程的复杂度，以及局部间隙未被控制时的真实压力。不把极限有限性当作有限网公式。

[InversePressure](proofs/InversePressure.md) 把真实压力二阶式按累计得分损失积分。[TransverseFlow](proofs/TransverseFlow.md) 把判据改写成不需速度的有符号向量流。无跳且下折不多时，占大部分损失的高压位置必须同时具有很小的受力转角和很高的最小横向费用。未获得费用或压力回升的无条件上界。

[MovingSquares](proofs/MovingSquares.md)、[EvenRoutes](proofs/EvenRoutes.md)、[DeepRepair](proofs/DeepRepair.md) 完成增长亏损下的原网修补。关键是圆盘投影带重数筛选、先按模四相同的长排跨断口，再由固定列相消控制短排横移。平方费用不用对数项。deep_repair.py 和 row_repair.py 已通过。

[FiniteProfile](proofs/FiniteProfile.md) 使用固定大亏损门槛，区别于 ThresholdMotion。[InversePopulations](proofs/InversePopulations.md) 在显式非退化带选出兼具两侧幂次的点数，不能假定它们都属于三次幂下界的好集。[PressureChords](proofs/PressureChords.md)、[ResetBands](proofs/ResetBands.md) 证明一次孤立开启后没有再下折不能承担这些点数上的深窗下降，且给出必须覆盖的墙力。反例核查包括取反函数的两种迹以及无跳的抽象分段凹模型。真跳与多次下折尚未分开。

[ForceArea](proofs/ForceArea.md) 在全部点对上补线并用凸函数的单方向切片估计局部面积。[ExteriorArea](proofs/ExteriorArea.md) 分开处理开菱形及四个斜切点，得到无需两墙力比有界的孔外必要条件。[FourFlows](proofs/FourFlows.md) 将面积分解为同点出发的四壁真实流。墙射线用完整多边形中点。force_area.py 以按距离独立的形式变量检验四网，末网有 7694 个开段横交对和 152 个过站。

[WeightedBars](proofs/WeightedBars.md) 用位移尺度和有限维闭像逐层消元。[PatchWork](proofs/PatchWork.md) 的弧上证明由 [StrongPatch](proofs/StrongPatch.md) 加强到首阶功的精确扣宽公式。之后 [DyadicWork](proofs/DyadicWork.md) 用两时刻和单时刻两种测试给出论文 II 右迹的逐层接触功、曲率份额及荷载幂次。dyadic_work.py 已核对 64 个深度的系数、63 个高维递推及 100 个三杆样例。

[ReleaseLayers](proofs/ReleaseLayers.md) 给出真实最优开启每层脱开一行及另一行在过渡阶保持紧的必要条件。[ReverseScore](proofs/ReverseScore.md) 用反向凸最小值分开闭值与右迹，得到第二实现强迫真跳的充分判据。[FrozenStress](proofs/FrozenStress.md) 得到分层线性检验、精确二阶锥系数和有限区间配方。frozen_stress.py 验证 32 组离散方差、12 个实际五点算例和 64 个标量链。下一步要控制模式间隙的累计费用，或用第二实现获得固定正孔中的真跳。仍未决定第一层深窗内的真跳问题。

[ReverseJets](proofs/ReverseJets.md) 通过反向凸问题给出第二份分层荷载费用证明。[JetBases](proofs/JetBases.md) 去掉事先给定右支的要求，证明原系数可用有限凸问题计算，给代数次数界。[JetRemainder](proofs/JetRemainder.md) 在论文 II 上增加 $O(h^{2\beta})$ 误差界及二阶系数的存在性。jet_bases.py 对 16 个十二点基和 10 个高维例子通过精确核验。下一步核对次项选择及取等基的解析延拓，避免把固定网格余项用于跨网格积分。

[SecondSelection](proofs/SecondSelection.md) 算出全部平方根开启在局部线性次项上的选择，[SecondBases](proofs/SecondBases.md) 用相对仿射空间内的删除处理并列面边界。扩充 jet_bases.py 后已复现十二点各自精确次项。固定正孔深窗仍待分离，尤其缺少活跃图从一个压力带进入另一个压力带时的统一估计。

[ScoreCapacity](proofs/ScoreCapacity.md) 与 [CapacityIntegral](proofs/CapacityIntegral.md) 已把第一层窗内无跳必需的绝大多数对数亏损定位到刚越过反向可行门槛的图。score_capacity.py 通过三个精确取等算例及 42,336 个积分检查。[SupportGraphs](proofs/SupportGraphs.md) 另给支撑点处的早实现判据。用户重申首要目标为 $J(n)$，下阶段直接检验 $E\approx1.29$ 第一层上的图与孔边，暂不继续拓展论文 II 的一般理论。

已专门回到第一层 $E\approx1.29$ 的受力问题。[CyclicCone (1)](proofs/CyclicCone.md) 从两个转向的系数得到有符号的区间增量。(4) 利用横向分离恢复附近平均升幅，解决 [SmoothedWork](proofs/SmoothedWork.md) 的近距离误差。按两种流量收费，再吸收放大横段的平方功，已得到完整矩形中所有标记排的结论。下一步针对含盘情形。

已处理任意例外盘的归一版本，见 [ObliqueDisks](proofs/ObliqueDisks.md)。关键是用所有选排子族的 (9) 依整链实际弯折分组，按共同截口积分才把分母恢复到同一段。待解决局部缺陷集中、孔边更小尺度及与损失的连接。

[OrderedDisks](proofs/OrderedDisks.md) 用有序坏段的距离递推建立横向小斜率的高度补偿。在选排上先截断真实位移，再把被截部分加回，这样穿盘也不丢功。核过非格接触的最近排、两表端点和幂次。仍需去除 (1) 的条件，并把这个结论用回上墙压力。

[SquareTail](proofs/SquareTail.md)、[StackLimit](proofs/StackLimit.md)、[WingPackets](proofs/WingPackets.md) 已把双侧横移变化时的横边功问题化到零比例列上的竖力传递。关键是同时按均匀列和实际竖力取样，不能把宏观分布无原子换成离散一致可积。下一步研究这些稀疏斜压力是否真正转向并供给横力。

[AtomicGap](proofs/AtomicGap.md) 用纯斜路径上的两步交换和有限网格上指数加权的一、二次矩，把集中缩到单步。现在需要同时有大斜力和附近 $c g$ 级横间隙。下一步处理这种局部重排，不能把纯斜步骤之间的横移当成只依排号的量。

[LoadedGap](proofs/LoadedGap.md) 已找到严格局部反例，坐标、荷载、任意有限支撑速度控制及加体力对偶均有证明。用三组 281 点精确网格核对全部点对和受力，再独立传播速度约束。下一步处理这个机制在实际方形中的远端条件。

[ArmWork](proofs/ArmWork.md) 从加权测试选出大荷载转向点和横移差，再由成批平移射线与完整带比较。独立求交验算发现折返步数中纵标号须取反号，已改为 $l+(d_i\mp d_j)/2$，78320 条路线及 2197 个投影检查通过。尚需排除再转向与切孔，深窗 $H>0$ 仍未解决。

[ProjectedMass](proofs/ProjectedMass.md)、[OuterWork](proofs/OuterWork.md) 已用投影差给出外侧两带的接触功上界。独立检查了上下墙截断、射线遇例外、差分求和中的因子二，以及面积界从单排到所有集中排的用法。归一到上墙力一后，(8) 中的 $.40$ 仍需定位。

[LoadedStrip](proofs/LoadedStrip.md) 给出长度与网宽同阶、压力有界的逐路支付反例，并用两个邻点的角度排除延长。[GapDescent](proofs/GapDescent.md) 证明了有限构型的斜接触选择及按列均匀取样的终止。前者用双圆求交、行列式独立求力，后者按有理数核对。

[InnerArc](proofs/InnerArc.md) 与 [ArcTransfer](proofs/ArcTransfer.md) 从刚核面边向内追踪。取梯度与外法向成角严格小于三十度的一段，由对称和凸性总能选到。普通内排继承严格递减的角度且至多单次换向，遇一对朝外方向同时非接触则取两种垂直速度和有限翻转。已对有理圆参数和支撑字串独立检查。

[ChainCut](proofs/ChainCut.md) 沿向右单调的链截上下竖力，不需要整段处在相同高度。结合 [HeavyChains](proofs/HeavyChains.md) 的固定方块和两级缩小截线，高力链的步数恰为 $m$，绕多一步不可能。[ExcessChains](proofs/ExcessChains.md) 又把截断外剩余功追到距孔有正余量的有界多个偏转点。已核对 2272 个侧向接触和端点算例及全部幂次。下一步检验这些偏转点的无限格受力极限。

[HexPins](proofs/HexPins.md) 和 [NoShortcut](proofs/NoShortcut.md) 用最短链固定点和外二格环带作锚。先定极限再定环带，任意长度单方向捷径在全平面净缺一点时均不可能。重跑 generic_phase.py 及 19683 组变差截面算例通过。后续需检验三向分叉。

[StarPerimeter](proofs/StarPerimeter.md) 引入相邻面上抵消的奇函数费用。结合 [NoTripod](proofs/NoTripod.md) 的平面分区排除了全平面净缺一点极限中的单号分叉。区间证书通过，换尺度及分盒方式也通过。添一个锚后再添锚所需的三臂条件仍未证。

[MovingTest](proofs/MovingTest.md) 以目标势的平滑正部测量源端，避免孔边可能有的归一化位移集中。未额外假定贴墙缺陷可补。在目标端先拼到两半贴墙网，再保留同一批标号换网，得分成本直接按逐点位移计。


[WedgeTransfer](proofs/WedgeTransfer.md) 已在较大孔的目标网实现保留位移积分的修补。二倍长排网避免使用短排跨镜横步，楔形内保持原竖向振幅，额外高度只沿楔形扩张，穿越孔边的集中项由 MovingTest 配对。复核新旧三个有限程序通过。下一步是把它用于连续损失起始处。


[FirstClean](proofs/FirstClean.md) 的共同能量偏移和截断损失求和完成。每个网格上只有 $o(m^2)$ 个例外点数。对其余点数，在起始跳点或高压点可以同时消除每个固定外部紧集的缺陷、贴墙缺陷、重载偏转和超过 $2/\sqrt3+o(1)$ 的余横力。两类受力图共同满足这些结论，下一步要区分自应力和只有趋于零的得分体力的平衡。主问题仍开。


[WingBudget](proofs/WingBudget.md) 将 FirstClean 的起始最优者与两翼标量传播作比较，得到中央带横移的三次方加权预算，近墙可能的上下冲突至多二次方。墙外转向不能直接反射，已改用两次墙内回路并平均。四类路线核验通过。

[TipBalance](proofs/TipBalance.md) 在 FirstClean 的固定起始损失段排除两个孔尖的最短贯穿链功集中，$B_x\le CmY$。关键在 (9)–(12) 的逐排常平移，有缺步从缺步算力，满接触用两翼已有的局部功。$5/32<\nu<1/6$ 的幂次、截断符号及逐边测试已核。下一步对固定外部全排用位移测试，研究自由边传给上下完整排的实际功，区分近自应力和自应力。

[AllExterior](proofs/AllExterior.md) 先取局部极限再耗尽孔外，扣最短链后全体剩余格功至多 $2\beta+CD$。使用 StressRatio §2 三角形与旋转后的 MarkedWork 消去通过两条穿孔晶线的全部位置，另用两次射线传播将 WingBudget 提升为离孔距离 $\gtrsim D$ 时的点态界。ProjectedMass 和 WingBudget 核验通过。待核算孔边六处有符号功。

[GrazingPorts](proofs/GrazingPorts.md)、[VirialRemainder](proofs/VirialRemainder.md) 在 FirstClean 取点上得到真跳自应力的必需整链最小流 $\sum r_P>.35mB_y$。斜切点的轻载原子是将此限制传到高压正则段时的余项。侧口有符号功、整数步、全局测试、半程费用常数及 ChainCut、TangentCuts、FaceLines 已核。仍需判定高压点上的轻载原子，以及有大整链最小流时正则运动与刚核的区别。

[ReachArea](proofs/ReachArea.md) 与 [TiltedArea](proofs/TiltedArea.md) 已核对可达体力、经验势管宽和出口的量词。先对同一带权误差求和，按各层最后一次离开低处的行程选投影。在倾斜方向以 $x+y$ 支付净升高，省掉一个小角度。下一步用两向投影约束非格接触，检验更窄的法向截力与累积有符号功。

[NarrowStress](proofs/NarrowStress.md) 的低区同时按两斜轴和法向轴的坏边投影并长计费，Cauchy 后可用 $m^\zeta a^2$ 宽的偏心截段。[ThinCore](proofs/ThinCore.md) 通过 $ma^2 Z=o(Y)$ 配对斜切点内层的几乎全部流量。指数与端点整数符号见 [核验](certificates/thin_core.py)。高压正则点尚余从内层到固定侧口的传递，应把非减截断在两个方向的侧口保持一致。

[ClippedPorts](proofs/ClippedPorts.md) 对全部干净带用两次排流量分部求和，缺口处用负部的单独界。非完整带只付投影并长和整数步数的费用。[OffsetCuts](proofs/OffsetCuts.md) 将法向力局部化到横距 $O(\sqrt r)$ 范围内每一段 $O(r)$ 的短截线。[ObliqueWork](proofs/ObliqueWork.md) 从固定宽度传到高度 $m^{-2/7}$ 的矩形，在 $B_y\ge m^{2/7+\epsilon}$ 的起始正则点去掉 VirialRemainder 的轻载项。指数端点、50625 个排流算例和 990 个有理接触区间已核。仍需降低门槛并区别大整链力正则点和真正自应力。

[OpenRows](proofs/OpenRows.md)、[FlatCuts](proofs/FlatCuts.md)、[ForcedFlow](proofs/ForcedFlow.md) 将门槛降至 $.165<1/6$，正则点必需的大整链流条件已覆盖第一深窗起始固定量的损失（除 $o(1)$）。重点处理了短截力二阶导数的代价、转向排端点费用和局部平方差。不再需要假设逐边轻载的切向流不能集中。仍未分开有大整链流的正则点与真跳。

[FlowTightness](proofs/FlowTightness.md)、[WallExcursion](proofs/WallExcursion.md)、[VerticalRelay](proofs/VerticalRelay.md) 把所需的大流量落实到正量实际竖力路径。水平余流用 $m/3$，两端底排变差用 SlitCapacity 的 $P$ 价格，按路径使用 MarkedWork 的两个修正投影。已检查竖墙补列、短底排两侧的符号、两临界水平线上的投影质量、路径总量与期望值的区别。下一步查斜切线的大弯折如何取得法向支撑，以及同一路径的多次弯折是否允许所有活动约束随间距变化。

[CriticalRows](proofs/CriticalRows.md)、[TangentApproach](proofs/TangentApproach.md)、[CornerRanks](proofs/CornerRanks.md) 已排除自应力中的大步机制。固定孔后不能再把 WallExcursion 的容差任意送到零。用整条斜格线的平方差投影原子，把非零偏移先化为可数种，再逐个检验。在角附近利用真实中央面排、首次编号增加和梯形内全部站点的平衡，首步也包括在内。真实高压正则点没有空面，不能照搬。

[CompactPorts](proofs/CompactPorts.md) 在固定外部截线间用行内平均的纵向总变差作双向截断比较，不用法向压力的收敛速度。[RankVariation](proofs/RankVariation.md) 对实际得分体力沿平行格线取平均，横向总变差有界，故只需有限个编号；用最后一条可用横排代替中央面。有限网格上若没有路径多次增高，附加接触测试 (6)–(7) 对所有延拓有效。尚未排除六口负功，尤其需将承载链的切向亏长从 $o(1)$ 改到 $o(g)$。

[BendingLoss](proofs/BendingLoss.md) 与 [TallCuts](proofs/TallCuts.md) 已给出斜口单链的同排性和亏长定位。账面不能将例外段也当作 $o(g)$，原因是上界含有斜率平方乘坏段宽度。幂次和离散序列检验见 [bending_loss.py](certificates/bending_loss.py)。下面优先回到深窗的竖力路径，区分自应力和带体力的情形。

[ChainRanges](proofs/ChainRanges.md) 与 [PairRelay](proofs/PairRelay.md) 已把端点高度界用于第一深窗的实际竖力分解。对 $4m^2-3k^2=1$ 证明删同排两步后的必要余量，核验了 99132 张离散高度表。对带体力的情形保留 RankVariation 的延拓例外。下一步要辨别同一链的更多增高步能否共同传力，及来自整链以外的墙反力项。

[RunClocks](proofs/RunClocks.md) 与 [RowRelay](proofs/RowRelay.md) 处理任意长同排单调段。已用 [run_clocks.py](certificates/run_clocks.py) 检验两个费用系数，另用独立通分及逐项装满程序重核同一批 $751436$ 个盒。当前的跨排或集中二选一也覆盖带体力的高压平衡。仅在回答同排两个特定步的问题时仍需 PairRelay 的附加条件。尚无 $J(n)$ 新下界。

[HorizontalRemoval](proofs/HorizontalRemoval.md) 与 [ScoreScales](proofs/ScoreScales.md) 已把前述两类竖力放回连续损失积分。使用逆物理得分上的等间距比较、带体力的贯穿流及实际接触余投影。当前缺口为如何在一段正长度的得分上使 (11) 中的左端超过费用。见 [score_scales.py](certificates/score_scales.py) 的有限检验。

[NestedFaces](proofs/NestedFaces.md) 和 [FaceDepth](proofs/FaceDepth.md) 在第一深窗得到有限深度 $O(m)$。关键是从下一层可动站点倒推同一凸面中的上一层可动站点，逐次只支付子面新增接触。含整数末层例外及单独选取一部分真实接触的情形。已核对 352216 个支撑函数等式和 11 个末层为直链的方格子系统。深度本身不控制压力积分。

[SupportBand](proofs/SupportBand.md) 用同一块内任意两项的直接比较和对数斜率取网，得到幂次例外界。保留了所有支撑点的 [PrescribedLoad](proofs/PrescribedLoad.md) 实际两面墙力，覆盖真跳和连续下折，也证明固定外部梯度扇区内支撑边到背面的有向路最多三点。已检验 19842 个带斜率比较、8989 组块次序及六向接触掩码。相邻项的单向误差不足以逐项累加。下一步研究同一接触几何的压力范围过大时会不会锁定。

[TransverseCuts (3)](proofs/TransverseCuts.md) 在三角域内用折线截断，逐排减去最小切向力，对余项分部求和后以非平行接触支付。两个零值端必须都包含在最小值内。原斜向取过三角域下尖的原水平公截线，得到立方界。另核对了半整数层和侧面、末步。只读查看主线至 f9ed169，仍在处理 120 点问题。

[RightTiers](proofs/RightTiers.md) 至 [CrossedFaces](proofs/CrossedFaces.md) 已核对真实压力层上界、旧点的锚定、未列入右图的起点接触及所有贴墙行。正向乘子在未投影的全部系数空间上取，局部缩放独立核对负行存在性。[DeepFaces](proofs/DeepFaces.md) 在同一批压力支撑点上兼顾两种连续下折和正的保留整链流。新增结果仍是必要条件，未排除无跳。

2026-12-30 UTC　[WindowPins](proofs/WindowPins.md) 和前置三篇证明固定部分站点时，原深窗内可有深度达 $c\sqrt n$、总损失 $\Theta(n)$ 的纯连续过程。已用 pinned_zigzag.py 核对参考格、正参数区间距离与局部消元。该例没有真实外部平衡，核心问题仍是解除固定后的 $J(n)$。主线只读核对至 f185774（120 点）。

[MotionPaths](proofs/MotionPaths.md) 给逐点路径。[TangentStops](proofs/TangentStops.md) 至 [ExteriorOpening](proofs/ExteriorOpening.md) 将原问题严格化到六边形外部。分成至多 24 个可平移块，对所有近接触有正投影。关键是按法线积分角误差计非晶向短边的总条数，取简单行程后才能允许反向容差。已用 cap_blocks.py 核对符号、尺度求和及三角格圆孔上的分块。主线只读核对到 173b70c。下一步追踪切点或外部实际堵塞，未改 $J(n)$ 的下界。

[FixedRows](proofs/FixedRows.md) 已用固定孔外截线上的总角误差和一个倾角与支撑线余量同阶的方向，将可删区推进到固定物理厚度。已核对投影重数与留边。不能在高度随网格下降时直接使用固定外区的角误差常数。

[SideSlopes](proofs/SideSlopes.md) 至 [JoinExterior](proofs/JoinExterior.md) 已修正变高度损失，用两条短弦间的反绕行控制所有穿线力，平均位移场给出不依赖墙压的有限得分比较。拼接时先作 $8R^2$ 小膨胀，再在插值后的位置做非负修正。单纯把可行运动缩短会违反等长接触约束。double_chords.py 已检查投影、插值和幂次。主线只读核对到 5d6ee80，仍在研究 120 点。下一步检验连续支撑点在六边形外部的整链运动，$J(n)$ 尚未提高。

未采用的方案是把 WedgeTransfer 中带一直标量化至斜支撑内侧，期望用得分代价减少横移。当接头放在 $|w|=D+\omega$ 时，靠竖墙两端横坐标接近，ShiftWindow §3 的中间直斜段长 $b_1>2D$，所需 $b_1\le D+\omega$ 失败。WingBudget (11) 只有 $O(D^2)$ 的相容误差，固定孔下不能用趋零的接头余量支付。


## 2026-12-28 UTC 暂停

按用户要求收尾暂停。副分支 research/bulk-jumps，最后一份完整研究稿为 6d745d5。本轮只做固定正中央孔及正错配，未改主分支，未恢复相邻删点研究或 Lean 验证。此前 [ChainTransport 暂存稿](drafts/ChainTransport.md) 已由 [完整证明](proofs/ChainTransport.md) 取代。以下历史记录中的“未证”指上一次暂停时的状态。

* **急降位置及幅度**　[SlitTables](proofs/SlitTables.md) 给出固定小正孔第一层分界 $\Theta(R_0)$，孔面积趋零时趋近 $E_*\in(1.29130,1.29600)$。[SlitHierarchy](proofs/SlitHierarchy.md) 与 [NineBands](proofs/NineBands.md) 给出同网格同批整数的九个不交急降窗。每窗只保证真跳或连续下折。[CapOpening](proofs/CapOpening.md) 给出在右侧严格增长条件下收缩窗口的总损失上界。
* **累计损失**　[FiniteBridge](proofs/FiniteBridge.md) 及 [WindowSum](proofs/WindowSum.md) 使首窗宽度可跨网格求和。[TipWork](proofs/TipWork.md) 将开头无跳时的剩余压力限制到上墙反力增长或两孔尖的弯曲功集中。
* **压力与适用对象**　按 [LayerSum](proofs/LayerSum.md)、[VerticalCone](proofs/VerticalCone.md)、[FacePressure](proofs/FacePressure.md)、[PortPressure](proofs/PortPressure.md) 的顺序读。$g\asymp1/m,\ \sigma\asymp1/m^2$ 且亏损有界时，非负自应力有 $B_x\le C m\log^{3/4}(2m) B_y$。得分平衡的局部估计在 PortPressure (1)，须保留体力。不能用自应力的空横弦直接推导连续损失上界。
* **恢复位置**　[GrowingFace 暂存推导](drafts/GrowingFace.md) 记录未核完的嵌套截线思路。先核查有限侧块的竖力求和和例外列，再考虑有体力的起始截线。深窗内是否有全局真跳、能否全部连续承担以及 $A(X)$ 的新下界均未解决。计算核验命令见 [证书说明](certificates/README.md)。

## 2026-12-27 的交接原文

2026-12-27 UTC，按用户要求立即暂停。分支为 `research/bulk-jumps`。最后一个完整研究提交为 `e524664`。等待用户明确要求后再恢复。当前方向为固定正中央孔下的全局真跳和连续损失，暂缓相邻点数删点传递及 Lean 验证。

## 本轮已存档的解析证明稿

设 $\alpha=\sqrt3/2$，$g=m-\alpha k>0$，$mg$ 有固定正上下界，$a_m=\alpha n/m^2$ 在充分接近一且严格低于一的固定紧区间，$t_m(E)=1/(m-Eg^2/2)$。

* `f37b3d7` 的 [FrontCost](proofs/FrontCost.md) 给出 $0\le E\le1$ 上的全局损失 $nmg\,C(a_m)\sqrt E+o(n)$，含右迹，并确定两半前沿。$C$ 在该文第 1 节定义。
* `e524664` 的 [FrontStress](proofs/FrontStress.md) 给出这整段的累计真跳幅为 $o(n)$，累计连续损失为 $nmg\,C(a_m)+o(n)$。若有真跳，其参数只能趋近 $1/4$ 或 $1$。这没有排除较小跳幅，也没有证明这两个极限确有真跳。
* `1348b28` 的 [ChainBlocks](proofs/ChainBlocks.md) 估计含中央孔的贯穿链总横力，仍含竖力因子。正文以此版为准。

## 未完成的工作

[UniformWindows](proofs/UniformWindows.md)、[IntegerPaths](proofs/IntegerPaths.md) 与 [TableThreshold](proofs/TableThreshold.md) 的深窗 $E\approx1.29$ 仍缺连续损失上界。尚未据此提高 $A(X)$ 下界，也未排除这段急降可以全部连续承担。

[ChainTransport 暂存稿](drafts/ChainTransport.md) 记录停笔位置，目标估计未证。恢复时先核对其第 2、3 节，再看末节列出的夹层传力与缺陷费用。当前记录不将此草案列为成果。本轮未做 Lean 验证，未改主分支。上次暂停的交接版本为 `34d62c0`。

## 上次暂停的历史记录

完整入口见[目录](README.md)、[量词](Results.md)、[给主线的说明](ForMain.md)、[未决问题](Open.md)和[计算证书](certificates/README.md)。各篇独立定义符号，尤其要留意 $N$ 有时是循环长度，有时是网格点数。

* **减少一点，负错配。** [参数 23 四原子级](proofs/ExactFour.md)在原来的同一有限间距，单空位匹配类跳幅为 $(0.2109150325\ldots+o(1))/k$。要推出无条件的全局真跳，须排除得分足够高的严格可行非匹配者。全平面单缺口性质是充分条件。[参数 11](proofs/OpeningBall.md)对应窗口在匹配类内无跳。[参数 47](proofs/OrderedPair.md)给出有序极小值比较，有限样本首项为零不能排除更小跳幅。
* **固定减少至少两点，负错配。** [TwoOpen](proofs/TwoOpen.md) 和 [LogUpper](proofs/LogUpper.md) 给出全局比较。对固定轨道、固定 $p\ge2$，$T_{n-p}-T_n\asymp (\log k)^2/k^5$。在有界循环参数且原 $n$ 点可行处，少点后的全局右迹超过任意可补回 $n$ 点的闭构型最高分，差额为 $\Theta((\log k)^2)$。这排除了靠直接删除传递原跳点的办法，仍允许其他构型产生跳跃。
* **正错配。** [VacancyWindow](proofs/VacancyWindow.md) 与 [StripCapacity](proofs/StripCapacity.md) 夹住改变可行端点首项所需的缺位规模。$m$ 为整数、$g=m-\alpha k\asymp 1/m$、目标压缩为固定 $E>E_*$ 的 $Eg^2/2$ 时，最小缺位数对每个固定 $\epsilon>0$ 最终超过 $k^{1-\epsilon}$，且至多 $C_E k/\log k$。这里比较的是最大可行间距。尚未找到独立的正错配全局真跳起点。
* **普通整数与中央空洞。** [RootTurns](proofs/RootTurns.md) 给出沿全体整数 $K(n)\to\infty$ 的证明稿。[较深急降区](proofs/UniformWindows.md) 尚未排除全由连续下降承担。本分支没有据此增加 $A(X)$ 下界。

## 历史记录中的相邻点数路线，继续暂缓

上次暂停前的优先顺序是跳跃传递、主线负错配、正错配起例。参数 23 的目标是直接给严格右迹上界，闭侧已有可行见证。可先看 [ExactFour](proofs/ExactFour.md)、[LocalLoad](proofs/LocalLoad.md)、[TwoLines](proofs/TwoLines.md)。任何非平凡单缺口反例都须在每个无平局无重号相位有至少三条原单位边变长至严格超过 $\sqrt3$。全局最优者还有局部载荷约束。[SlowTail](proofs/SlowTail.md) 和 [Outgoing](proofs/Outgoing.md) 对大收益情形有额外要求。尚未把这些条件合成排除定理。

## 暂存的未核草案，不能引用为结论

暂停时在试图改进上述端点下界。以下只为恢复时保留参数和待查环节，未经完整推导、独立核验或形式化。

1. 先不带权。令 $h=\sqrt{\log m}$，$G=|m-\alpha k|\asymp1/m$，$\ell=m-\sigma$，$0\le\sigma=O(G^2)$，取 [VacancyWindow](proofs/VacancyWindow.md) 的 $d_c$。希望在 $d_c\le m e^{-C_*h}$ 仍可推出正号和 $2\sigma/G^2\le E_*+o(1)$。用 [TurningPaths §1](../paths/TurningPaths.md) 的分层筛选，阈值改成 $e^{-100Kh}$，$K$ 大且 $C_*\gg K$。在整张反射网中按总半径 $D$ 删盘，盘外位移上界记 $H$。补零后尝试用 [HoleRounds (9)](../paths/HoleRounds.md) 控制能量 $\sum|\Delta u|^2\lesssim m H^2$。
2. 取 $\lambda=G+e^{10Kh} H^2$，指数系数固定，不随各轮改变。用完整横排端点控制水平分量。自距目标水平镜面 $d$ 的一排出发，水平符号依次为 $+,-,+$，三段斜步长度取 $2\lfloor d/4\rfloor,2\lfloor d/2\rfloor$ 和补足 $2d$ 的余量。拟按起始列计坏路径，末点差一个横步的情形另用平方和。目标为除 $o(m^2)$ 个顶点外得到 $O(\lambda)$。再按 HoleRounds §4 的转向树，以局部质量阈值 $e^{-t}R$、长度倍率 $e^{t/3}$、最后多转一次得到
   $$
   D'\lesssim e^t(D+m e^{-10Kh}),\qquad
   H'\lesssim \exp(C\log m/t)\lambda .
   $$
   试取 $t_j=h/(j+1)^2$，约 $\lceil\log_2\log m\rceil$ 轮，再用 $Kh$ 清理一轮。须核对常数、反射延拓、盘的累计及最后的 $H/G$ 界。
3. 若达到 $H/G\le e^h$ 且 $D\le m e^{-8Kh}$，拟在含竖向反射的整条矩形上补零。核对密墙横边、投影恢复和补零切边后，用 [RowBending §3](../paths/RowBending.md) 累计竖向负变差，再按 [RowClocks §2](../paths/RowClocks.md) 过滤起止排、稀疏抽排和取最大包络。须保证实际每排的水平平方和在这些操作后仍保持下界。半整数 $m$ 没有两端都贴墙的长排，另有按转向处所需的单侧水平界调整奇偶的想法，未核。
4. 带权版本拟把中心半径 $r\ell$ 内的点清出，改填留出两单位间隔的三角网。设 $b=1-\alpha n/\ell^2$ 且 $d$ 为得分亏损参数，试用外部权下界和角度计数，将补后容量亏损估成 $O(r\ell+d/r^2)$，取 $r$ 与 $\max(\sqrt b,(d/\ell)^{1/3})$ 同阶。尚需检查饱和补点、圆周截断及表面误差。

这些草案即使成立也只涉及端点与总损失。真实内部跳跃仍须严格比较同一有限间距的闭值和右迹。

[TipClusters](proofs/TipClusters.md) 把六口负功定位到任意固定小切点邻域中的大分量。只用实际正荷载接触，允许删总荷载 $<cg/10$ 的一批。关键是 [ArcWork (2)](proofs/ArcWork.md) 对整条截线取带权上确界，再和同一位置的薄层应力迹选线相交。[SmallClusters](proofs/SmallClusters.md) 的整数多项式下界用驻点的乘法矩阵，不要求图刚性。tip_clusters.py 复核了消元、格距和幂次。暂未排除有多次增高或存在越来越大的缺陷，主问题继续。

[ChainAnchors](proofs/ChainAnchors.md) 已将反向子图降到每组分叉点四个实变量。对共线锚，用截断垂距和图距离给出一般延拓，须限制锚误差乘直径。长直线反例中此积趋于 $1/4$。chain_anchors.py 通过。
[WorkRoutes](proofs/WorkRoutes.md) 采用有符号边和做两种检验。逐层的 $Q(C)$ 要把关联到外部的边也算在内，扣掉 $\sum_C |b_i|R_i$ 后能一直向下一层分配。$R_i=\min(1,m^{.09}e_i)$，ArcWork 还剩 $.005$。实际有向路和嵌套选择尚未耦合。work_routes.py 以有理数核对 90 和 330 步、零及非零体力。不用这些链作为最优者。
[TerminalEnergy](proofs/TerminalEnergy.md) 在每个嵌套分量上作实际荷载的调和消元。(2) 无直径限制。(5) 中改取不截顶半径，代价是允许另删的边权须相应减小。对无界直径有 (7) 的精确配方。terminal_energy.py 已通过。下一步把边界矩阵用于真实压力的转动费用，区别实际平衡与零体力。
[WallMemory](proofs/WallMemory.md) 已把力的对偶范数用于不要求换支连续的得分比较。记住 $G$ 以先后两点的间隙差定义，第一份荷载取先点的真实平衡时会多出 $-\rho d$，不能丢掉它再讨论等号。wall_memory.py 通过。
[PressureDrift](proofs/PressureDrift.md) 已完成，pressure_drift.py 以拱高独立求导，验证保留和改变接触行时的 (4)。若不按全部行的最大比率估计，(5) 还可以用 Hessian 吸收。下一步要下界 $T$ 并分离保留和松开的行。
[CappedCapacity](proofs/CappedCapacity.md) 给有限得分尺度的凸检验和带符号积分，capped_capacity.py 通过。对新得分应取新的反向最优流，不能再把中心平衡当作 (11) 的取等证书。未得到开窗内真跳。
[ProjectedPaths](proofs/ProjectedPaths.md) 和 [DeepProjection](proofs/DeepProjection.md) 已完成，核验 16 套非整数列表及整数深度二的子列表。三类墙端路径即可算全深度，也能测量非零得分力的误差。注意删路径不删边。下一步用三类最短路的标量差处理 $E\simeq1.29$ 时上墙抵消。
[StripAnchors](proofs/StripAnchors.md) 有三排精确判据及最大流等式，独立枚举 11440 张带锚图和 96 个带权删边问题通过。两路单边例 $Q=4s h$ 说明只查锚对会漏项。用于真实平衡时须保留 (6) 末项。要查上外排附近最大值原理与满秩条件能否阻止连接边，留意连接边可有一个零步端。
[StripRank](proofs/StripRank.md) 解决任意增添分叉后的窄三排问题。计数核验通过。不要将三角形外分运动的得分改进逐个远点下界为正，单点可能是负的，必须加总。(6) 是截线上的力而非越带边数。
[RisingBlockers](proofs/RisingBlockers.md) 对闭值全局最优者用有限上移及高点分隔。通过有理常数核验。要先在未裁切的原图上合并非锚点，外锚仍只计实际单位接触。未控制 (7) 的深处不利体力和多排障碍。

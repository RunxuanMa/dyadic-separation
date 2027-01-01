# 交叉点与断排翼续研记录

本记录只跟踪本次交叉点、断排翼方向。在副分支另有工作的情况下，独立记录以便两边分别续接。当前未得到任何新真跳下界，也没有证明任何深窗无跳。

## 2027-01-01 UTC

由 88636d1 的 [TailFlux](proofs/TailFlux.md) 继续。旧的有号末段最大值有真实二维局部反例，见 deb4a2b 的 [OrderedRelay](proofs/OrderedRelay.md)。同一例子又被 [NormalSeams](proofs/NormalSeams.md) 在真实斜向最优内段上排除。不要再试图只对有号极值用单向 Gronwall。

1. 73045e3 的 [HornShift](proofs/HornShift.md) 用谱不等式实现有限六臂的任意选份同侧重接。一次改动可能要付两份入口。重接网大小没有统一界。
2. 3c08817 的 [LongArms](proofs/LongArms.md) 和 [SameSideFlux](proofs/SameSideFlux.md) 解决重接网直径问题。在整个无界网使用按六个方向截断的格排平均，在径向单调公式选出的圆上接回实际位移。结果是两条相邻正方向按同一旋向读的正部通量在任意内交叉点不增。可用 SideChords 做逐向积分，无小错配限制。
3. [WallFlux](proofs/WallFlux.md) 和 [WingAtoms](proofs/WingAtoms.md) 把这一步接到断排翼。短排镜点未必分离，不要假定整张镜网可行。只在长排上通过墙，另用两个斜方向转接。下半翼横功由下接口竖力与断排侧横移的共同原子支付，上半同理。中央水平线还要留一条斜切线入口。这里只把**力**跨斜切点传递，没有假定标记跨点连续。

核验用 python3 -B certificates/horn_shift.py、OPENBLAS_NUM_THREADS=1 python3 -B certificates/same_side_flux.py 及 python3 -B certificates/wall_flux.py。前一项按 Horn 原递归，第二项为独立一阶格网有理对偶，最后一项检验墙边整数投影。都不代替极限证明。

下一步先用得分最优性检查断排侧横移迹能否有跳点，尤其 $x=0$ 的墙端。可在 WingDiamond 的可行目标网上逐列缩小横移，保留左右两方向投影不等式。若遇到近墙端口反序，须保留反序本身的代价，不能直接把完整带横移零值延至断排。同步检查剩余中央水平线的斜切输入。完整排的功和真跳的分离尚未完成。

4. [WallTriangle](proofs/WallTriangle.md) 从得分最优性推出开带的墙边横移迹为零，按高度几乎处处。关键是用 $i=w-x,j=w+x$ 的格编号，在一列投影有单侧界时，用另一行的后缀最大值同时填平一个三角形。这只动比较格场，尖端仍逐步合格。核验用 python3 -B certificates/wall_triangle.py。切勿在 WingAtoms 的单一入口或一个水平力线的墙端直接调用几乎处处结论。

5. [WingSorting](proofs/WingSorting.md) 给出保持孔外强极限的格场。横移一增长，两条来自左边的斜投影都取等。再有一条从受力体积内部通向下口或上口的投影等号路。沿向上折线读横移差，每次右推只把相邻两数作一次受限双随机混合。下端高度非减时可在三角内判零。使用 python3 -B certificates/wing_sorting.py。这里保留的是投影等号，不是原物理网接触力。

6. [DropTransport](proofs/DropTransport.md) 的截断传递律用整排高度下降步，逐列支付反向观测的投影正变差。靠墙的开三角形 $0<x<D-|w|,\ w\ne0$ 内根本没有输入可到达。下半 $P$ 沿两个离墙斜向非减，上半 $-Q$ 同理，因此**真实**水平接触功在两开三角形为零。核验 python3 -B certificates/drop_transport.py。支撑限制还未覆盖中央水平线和三角形外部。

7. [CenterWave](proofs/CenterWave.md) 将两个三角形接到中央线上。对 $0<x<D$ 的两侧宏观迹有 $u_-=u_+=(P_--Q_+)_+/2$，$J=(Q_+-P_-)_+$。用一条截断的非增函数做有限薄带替换，按带厚除得分时竖向项消失。核验 python3 -B certificates/center_wave.py。故中央线在此只能在从墙开始的零横移初段上有真实水平功。要再控制从该段孔侧传入的异常标记，不能直接认为零横移蕴含每一格标记为零。

8. [WallSaturation](proofs/WallSaturation.md) 只读中央线 $w=0,\ 0<x<D$。在 $J=q-p>0$ 的初段上，正标记全无。若 $\Lambda\{0\}>0$，则 $p,q$ 恒定，所有负标记恰为有限个短排，各排轴力都等于 $\Lambda([0,x])/\alpha$。因此整段中央线没有真实水平功；连同 6–7，内三角形全无横功。证明利用两相邻长排夹住短排，逐排比较可用高度差，有限表上剩余量的平方支配任意一排的弯曲能。传过新原子时必须保留先前的竖力。核验 python3 -B certificates/wall_saturation.py。下一步处理起始无原子的情形，及负标记能否在初段终点接到足够的反力。仍须覆盖外部三角及完整带。

9. 零墙端竖力确有二维局部障碍。[ChannelWidth](proofs/ChannelWidth.md) 求出三排共同重排的最小横宽，[ChannelScore](proofs/ChannelScore.md) 在固定外部及固定格位邻域中最大化所有点对距离和。$T_1$ 处必须改用墙上两点的圆交点，否则有有限严格改进。[ChannelForce](proofs/ChannelForce.md) 给从墙出发的精确受力，中央水平功为 $\epsilon/2$，墙端竖力无原子。[ChannelBlock](proofs/ChannelBlock.md) 让 $O(N^2)$ 个点全部可动，得严格局部极大。[ChannelLoad](proofs/ChannelLoad.md) 用逐列望远镜和线性规划对偶，允许任意趋零速度的归一化得分体力。运行 OPENBLAS_NUM_THREADS=1 python3 -B certificates/channel.py。全部仍需外部输入，不是原方形的全局反例。特别是向孔方向始终有正横力输出。不要再用纯局部平衡排除此模型。

10. 研究优先级已调整。先按 research/honeycomb 的 3398e776 只读复核，反向检验即使内三角和中央线横功完全为零，九窗总连续损失预算是否有缺口。暂不继续细分墙端，尤其不得把上面的局部模型当作真实最优者、把有功直接当作分数下降。

11. [NineBudget](proofs/NineBudget.md)、[LayerStress](proofs/LayerStress.md) 交付反向检验。固定 $r$ 选 $9r$ 个同范数第一深窗，(9) 给出每组的精确差额。格邻横功在 (8) 是减项，消去全部断排横功仍不排除完整排承担约一半的归一化接触功。不能由此断言有真实无跳模型。更强的限制是，给真跳配上闭值最优者的自应力原子，**真实**平衡的全量恒等式仍精确成立。每个被跳过的相对层都可在起点构型上取得任意大的真实体力墙力，但实际得分有错层，不能用正则速度。下一步优先用完整排的活动性、最小代价平衡及真实接触运动。蜂窝 3398e776 的 WallIntervals §§1–3 已独立核对并在 NineBudget 重证所用项；WallSpread、ExitMark、NarrowFront、GateRanks 的附加条件未用于此项结论。暂停墙端细分。核验 python3 -B certificates/nine_budget.py，只验证代数。

12. [LogTangent](proofs/LogTangent.md) 的相对求导引理同时对所有纤维点成立。由此给出受力格位只有固定种平移（或接触功误差满足明确相对条件）时的真实压力界。[AvoidLevels](proofs/AvoidLevels.md) 在 $1.29584$ 至 $1.29597$ 内先避开有限例外能量，再对所有充分大整数选择 $9r$ 窗。此类正则段合计下降 $O(n^{-\xi/2})$，不乘换支次数。运行 python3 -B certificates/log_tangent.py 独立检查 $54$ 排的阈值见证和三种平移的真实单位接触样例。尚未控制任意多种位移，或证明该类必占固定得分。下一步从完整链的实际竖流读高度分布，检查总量反例能否沿每层支付。

13. [ThroughLevels](proofs/ThroughLevels.md) 同时按高度检验两个完整排带，**同窗**共用从下到上的完整路径。NineBudget 的等长双折若让整链承担一单位升高，要求中间两截口间 $D_{\rm mid}\ge .145-o(1)$。若每链两个最大步承担至少 $1.28$，下界为 $.0101-o(1)$。[CutBalance](proofs/CutBalance.md) 将按功覆盖的 $K$ 种高度归结为可数闭例外能量，选网可避开。允许种数增长后，形式分层流有稠密反例，包括各链真实长度与高度的换算。仍未实现链与链间的斜接触。运行 python3 -B certificates/through_levels.py。下一步要限制 $D_{\rm mid}$ 的来源、检验小振幅多次往返及完善其余力部分。

14. [ReturnRays](proofs/ReturnRays.md) 在 $R<d<.02$ 的对称口上证明回落至多为中央有限多个最大原子的质量之和。逐高度只有切点半射线与两口间整条直线两种。后一种由 [ReturnRanks](proofs/ReturnRanks.md) 定量限制在有界个斜格号上，且要求沿该线有严格的横移跳差和反向的切向投影跳差。换号时保留真实左上接触项，不能由未受力的格步直接认定斜功。运行 python3 -B certificates/return_rays.py。下一步用目标网的三向投影比较，检验这种双重跳差是否违背得分最优性。

15. [RankPaths](proofs/RankPaths.md) 在原格测两种横穿投影的余量正部，改动再由 SameTransfer 转为同点数的真实目标网。全局得分比较迫使任意合适内块有低费用横穿。若有避孔直路回落，固定这样的路后上下平移又必有正的平均费用；差额按倒斜步段的转折点精确收费。因而排除了没有足够转折投影变化的直路。未界定所有路径的转折总量。[RankPulse](proofs/RankPulse.md) 给固定侧边的局部反例，不能只凭两迹的严格间隔切掉横移跳差。运行 python3 -B certificates/rank_paths.py。下一步对接外部蜂窝快照 869a23e 的 ChannelReturn、ChannelScale 和 ChannelClose，分离切位原子与其余直路。

16. [ChannelCheck](proofs/ChannelCheck.md) 独立检查 869a23e、5b053b1 所需的闭合、长度和截力费用，明确不同口的远区系数。[BothSides](proofs/BothSides.md) 对同一端点对用左右两套严格比较，把截口范围放宽到 $R<\delta<T$，在 $R\le|c|<2\delta-R$ 每个高度至多两个中央位置，且切位与直路不能并用。整个斜切半边上的轴力恒定，另一半若也通过切点，必须在离开断排区以后转向。[PairedHits](proofs/PairedHits.md) 证明两个完整带长步合流的下界。功饱和且几乎全是等长双折时，至少 .2422 路径质量回落不小于 .6；双大步条件给 .1798 和 .058。运行 python3 -B certificates/both_sides.py。仍未排除切位原子大、内带整链或无界层数，更不能以位移回落代替得分损失。

17. [RankSplice](proofs/RankSplice.md) 的上下两条阶梯接缝可以改变切向投影。[NoStraight](proofs/NoStraight.md) 在真实格号上找时间平均的两种横穿余量，保留到比较网后用全局得分比较。得到第一深窗相对起始损失趋零时，任何固定孔外内段上单一斜格号的 $g\sum|\Delta W|^2=o(1)$，两种斜接触功在整个开带内部为零，水平功只能在中央线。**全部避孔直路正回落都被排除**。任意固定 $R<\delta<T$ 的两长排口之间，所有正回落合计至多 $\Lambda\{-R,R\}$，不需 $GD$ 小。运行 python3 -B certificates/rank_splice.py。下一步只查两条斜切线：切点以前、以后可用一致投影小量，缩小到切点的邻域不可直接套用。仍要区分完整带整链功不饱和及回落为零时的无界高度分布。

18. [TangentDrop](proofs/TangentDrop.md) 对任一正回落，指定一个斜切点的实际角度平方代价。出射端恰为直线延长线时保留单侧格号次序。[OuterTangent](proofs/OuterTangent.md) 在 $M\le C m^{-\nu},\nu>1/2$ 时迫使实际路径进入物理宽 $C m^{2/3}$，用路径自身平方和计穿盘尾部。[NoReturn](proofs/NoReturn.md) 将 SlantRecords 的链表部分用到第一深窗。$M=o(m^{-2/3})$ 时任意 $R<d_\pm<T$ 的两口无正量回落，包括自应力和原 $B_y/m^{2/3}\to\infty$ 的得分平衡。整链的双大步类别至多承担 .856，等长双折齐备时整链至多承担 .8051。CutBalance 在这类平衡上去掉中间备选项。核验 python3 -B certificates/return_costs.py。尚须推进到 $M=O(m^{-.111})$，且需考虑 $D<d\le R$ 的两切点路径、余力、复杂链高。不能把此条件下的路径位移结论当作任一得分窗内无跳或有跳。

19. [InnerSections](proofs/InnerSections.md) 保留固定锚，在物理距离 $m^{4/5+\epsilon}$ 的侧面截断法向流，按实际穿口分力给缺头的路补值。借用 NarrowStress (1)，所有普通层都可按首次越列处理，原 $N\ge\eta_0$ 不是必需。NoReturn 的上墙反力门槛降为任意固定 $\nu>3/5$ 时 $B_y^{\rm orig}\ge c m^\nu$。对九窗连续段仍差指数 $22/45$，尚无整链饱和或高反力积分上界。运行 python3 -B certificates/inner_sections.py。下一步区分轻链位置、局部格缺陷的角度成本和可从受力反向逼迫的弯曲量。

20. [RowSlices](proofs/RowSlices.md) 对完整两带每条实际长排分别用前、后容量。$S=2(T-d)\ge.574,\ d>R$ 时，若一条排仅略去 $.001m$ 个格位就能落在宽 $.02$ 的区间内，则其余点向内高度都小于 $.032$。这类横步两带合计功至多 $.064$，无需切点假设。整排振幅趋零时至多 $.018$，排除了 CutBalance §5 分层多折表。核验 python3 -B certificates/row_slices.py。跨度由许多小步爬升的排、异常列上的集中传力仍可能绕开，需要研究每个高度的可达区和相邻实排的费用。不能将此理解为所有小步都已排除。

21. [Accordion](proofs/Accordion.md) 让等幅小折与三脚斜接触真正相接。任意每层切换位置，$w^2\beta\le .01$ 的有限矩形全点一阶刚死、有正自应力；全宽延续的内部排可合付一单位真实横功，但需上下输入。[AccordionSwap](proofs/AccordionSwap.md) 固定四条长排的外边界，在原间距作有限重排，真实得分严格提高。可只在近似同相的一小块使用，需夹层两侧余量。精确全宽时用真梯度把三排的换向位置定位到同一有界列带，故必能替换。运行 OPENBLAS_NUM_THREADS=1 python3 -B certificates/accordion.py。反向检验仍无 $C_{\rm rest}$ 总界，下一步研究不齐振幅的长坡、没有侧余量的锁住块与完整排逐列力的传递。

22. [TurningPorts (9)](proofs/TurningPorts.md) 用夹层切向力平衡，真正贯通两截面的同排水平力有好符号，可从侧面项目扣掉。即使只选部分链，(5) 仍可统一付清。[GradedSections](proofs/GradedSections.md) 允许通道外换排，中段按实际投影亏损分档，每次只列本档。第一深窗两口 $d_\pm>R$ 时无正量回落的条件降至固定 $\nu>7/12$、原 $B_y\ge c m^\nu$ 或自应力。核验 python3 -B certificates/graded_sections.py。与九窗保证值的指数差降至 $17/36$，仍无 $9z$ 的严格缺口。下一步压缩坏层在首次越列时的立方根项，特别是法向路在同排走很远时究竟能否一直承担大力。

23. [SlopeProjection (6)–(11)](proofs/SlopeProjection.md) 在有缺陷的薄夹层中补入所有近直通链。允许其角度平方和远超两条原链。检验函数逐链按斜率内积取凸组合，负的交叉功被正交掉，全部相邻检验的正超出量由一份平方和控制。两辅助链之间的压高比较还去掉了常量切移。[ProjectedSections](proofs/ProjectedSections.md) 降低第一深窗的反力门槛到固定 $\nu>9/16$。运行 python3 -B certificates/slope_projection.py。与九窗所需指数仍差 $65/144$。下一步考虑厚层的变化排号、贯通路径中没有稳定法向参考高度的部分，或利用实际力层的收缩进一步改进对侧区的收费。

24. [RankShiftProjection](proofs/RankShiftProjection.md) 允许辅助链换排，按两端参考高度差作仿射纠正；[SmoothProjection](proofs/SmoothProjection.md) 以偶延拓平均测试值、奇延拓平均斜率，改用含原斜率的正定内积。[SmoothedSections](proofs/SmoothedSections.md) 用无盘长缓冲和高处振幅把第一深窗反力条件降为固定 $\nu>14/25$、原 $B_y\ge c m^\nu$ 或自应力。运行 python3 -B certificates/smooth_projection.py。反向代入指数差仍为 $101/225$，尚无 $9z$ 缺口。继续压缩常量的价值有限。外层 $M a_0^{-3}$ 与 $\sqrt m B_r^{3/2} Z_r$ 要换估计，另须寻找对全部整链功或连续得分的直接限制。

25. [RankColumns](proofs/RankColumns.md) 用局部格架和边界链把换排区间总长从 $O(h(1+N))$ 降为 $O(N\log^2 m)$。[MeanHeights](proofs/MeanHeights.md) 给任意上排在共同实际横坐标上的有号平均下界，允许单点下沉。[MeanFlow (1)](proofs/MeanFlow.md) 先按贯通水平力加权平均再只正交一次，用带二阶项的内积和有跳的参考排号得到 $O(Z\sqrt{k h(1+N)}(1+\sqrt{Uk})\log m)$ 主费用。[TwoAnchorTrace](proofs/TwoAnchorTrace.md) 用两侧定切向误差，去掉厚的干净层的转角费用。[HalfReaction](proofs/HalfReaction.md) 证明第一深窗两口 $d_\pm>R$，原上墙力 $\ge c m^\nu$、固定 $\nu>1/2$ 或自应力时无正量回落。运行 python3 -B certificates/mean_flow.py。内层不再提高外段门槛，但九窗的反力指数仍差 $7/18$。下步研究外层坏盘透过的接触路、未匹配斜层缺陷、切点法向体力在何处进入。要关注 LayerStress 给出的静力障碍，另找只对正则得分层有效的估计。

26. [SlitTimes](proofs/SlitTimes.md) 将长排的列缝时刻用于相差三个半格的短步，证明第七宽度精确极限中最早七步及中央屋顶的横移时间一致可积。短排可只有一个步。[NullLevels](proofs/NullLevels.md) 用每个有理阈值的达到图形与实际力路相遇的区间，证明值域零测且横移一致可积时所有斜段净高差绝对值的流量积分趋零。$R=R_7$ 的第一重极限在距孔尖任意正余量的完整带有 $A=H=EgB+o(1)$，不要求最初为单个七倍速前沿。运行 python3 -B certificates/slit_times.py。反向将 NormWork (4) 的系数二降到一，仅适用于这个极限。还须排除切点超额、处理任意 $G$ 的双重一致性和持续高压，不能移植到第一深窗。

27. [HalfRays](proofs/HalfRays.md) 在两个孔带上对 $D<d_0<R$ 的切线界点超额，将 SlantRecords 反力指数从 $2/3$ 放宽至每个固定 $\nu>1/2$。第七宽度邻域有 $EgB_{\rm far}/B_y\in[1-\epsilon,2+\epsilon]$，按先孔带后 $G$。精确 $R=R_7$ 第一重序列的比值趋一，任意紧 $D<d<R$ 带不再承担正量横功，外带全部横步按流量扫出的高度密度在 $L^1$ 中趋于单位区间指标。反向检查 NormWork (7) 仍有 $N$ 倍换算。运行 python3 -B certificates/mean_flow.py 和 python3 -B certificates/slit_times.py。

28. [SlowTrace](proofs/SlowTrace.md) 去掉 NullLevels 关于横移的时间一致可积假设，两个孔带皆可用。将横移集中的任意稀疏排装入许多短带，控制新增切口总误差，证明有号斜增高的极限只在慢于晶向的曲线读取高度场的绝对连续部分上产生。上限另有高度值域长度及 $E_0G|I|/(2\sqrt3)$。净变化绝对值按连续斜段取。它不排除高度场有平滑上升，亦不控制真实得分下降总量。

29. [ZigzagRise](proofs/ZigzagRise.md) 给真正的二维单位接触、两侧墙、两端竖荷载和逐点非负平衡，斜功有正下界，$EgB/A$ 可逼近二。[ZigzagSwap](proofs/ZigzagSwap.md) 分批扩张再合并，保留两端长排在原间距、原点数严格提高得分，允许内部仅有平均近似。运行 python3 -B certificates/zigzag.py 检查实际坐标、逐点平衡和新旧分离。故截口内静力允许二，最优性却排除这一族。尚无任意端排结论或九窗总降幅界。

30. [FrontTiles](proofs/FrontTiles.md)、[FrontReplay](proofs/FrontReplay.md) 在同一窗口的比较网上保留快慢界线的共同扣宽量。[NoSlowPlateau](proofs/NoSlowPlateau.md) 排除任一连续开区中横向恒值、向内升高的高度场，不再规定端排。按丢失的能量逐段补排，[HeightTangents](proofs/HeightTangents.md) 证明任意连续放大极限的单侧最小值等式，并在第一深窗与第七宽度各自起始序列的完整带上得到 $\partial_t^a v=|\partial_x^a v|$ 几乎处处。运行 python3 -B certificates/front_replay.py。反向检验仍允许沿一个晶向不升高的坡，面积零测的脊线也可能传力，不能把 SlowTrace 的单路增量或九窗真实连续损失置零。

31. [PhaseVariation](proofs/PhaseVariation.md) 在实际网上控制横移相邻排的变差面密度。[LocalSlant (3)](proofs/LocalSlant.md) 用任意小空间区间的平均横移测试真实平衡，扣去折步平方后可用整区间的本质下确界。净斜功非零时须有正长区间，几乎每列都要有严格正下界的横向绝对连续斜率，单条细脊本身不够。[LinearSlits](proofs/LinearSlits.md) 给每道缝未用高度收一次费用，第一深窗 $R<d\le .0016$ 截口以外两半平均连续增量和接缝余量合计小于 $.02212$，给出按区间长度加权的真实力路限制。运行 python3 -B certificates/linear_slits.py。反向检验仍有紧夹在折步之间的短区间、整排贯穿力与归一化反力积分，尚不能推出九窗必跳。

32. [ClippedTurns](proofs/ClippedTurns.md) 在两墙横移之间截断，把接近晶向的路径费用按两方向时间的较小者支付。[TurnBudget](proofs/TurnBudget.md) 合并宽窄区得不带宽度权的斜功界。[SeventhTurns](proofs/SeventhTurns.md) 在第七宽度右侧将其接到 $D<d<R$，两半斜功合计至多 $C(\sqrt{G\delta}+G\delta+\delta)$，$\delta=R-R_7$。[PhaseTargets](proofs/PhaseTargets.md) 在自然密度一点数上选任意多窗使 $G\delta$ 小，所得斜增高趋零仍带反力条件。给出不能全整数选取的点数列，并证明不能用同范数的两窗同时满足小乘积。运行 python3 -B certificates/clipped_turns.py。没有得到真跳计数；反力门槛和 NormWork 的得分换算需另查。

33. [SeventhTips](proofs/SeventhTips.md) 核对第七宽度上的孔尖功估计，得 $.111<\nu<\xi<\kappa<1/9$ 时全部正则高层都有 $B_y\asymp p/m\asymp Z$。因而第 32 项的密度一选网可舍去总量 $o(z_n)$ 的正则得分层后无条件读出小斜功。[WallRemainder (1)、(4)](proofs/WallRemainder.md) 用沿路径分段的角度费用，不用格网，给水平墙反力扣除最短链后的极限密度上界 $1/2$（用 $y/\ell$ 坐标及 $\ell Y$ 归一）。空弦对应整段余力 $O(\sqrt m\,Y)$。运行 python3 -B certificates/all_pressure.py 及 python3 -B certificates/seventh_radius.py。

34. [RoofTrace](proofs/RoofTrace.md) 在精确 $R=R_7$ 的第一重序列，把水平孔尖高度上所有标记链的增高合成一次端点比较。[TipEntry](proofs/TipEntry.md) 把这些链的两翼功与全部远侧相加，$B_y=1,\ M=O(m^{-.111})$ 下 $1-o(1)\le EgB_x\le1+L_i+o(1)\le2(1+c)+o(1)$。$L_i$ 只用断排内侧 $q<d_i<D$ 的四条切线超额，$M=O(m^{-\nu}),\nu>1/2$ 或自应力时 $L_i=o(1)$，故 $EgB_x=1+o(1)$，包括远侧以外。用 python3 -B certificates/wall_remainder.py、marked_work.py、mean_flow.py、slit_times.py 核对。曾漏掉横步使斜格编号差超过排差的情形；现 TipEntry (4) 中用反射的记录比较补齐。反向代入仍有 $N$ 倍换算。要继续处理任意大固定 $G$ 的双重极限，以及满足 (2) 的实际平衡怎样随得分移动。

35. [SeventhLines](proofs/SeventhLines.md) 把单线松弛排除推广到第七宽度，给两翼的高度读数。[MarkedTrace](proofs/MarkedTrace.md) 移动比较块，把任意选出的最短链横步按端点差和外侧平台误差收费。[WholeWall](proofs/WholeWall.md) 因而先定第七宽度右邻域再允许任意固定 $G$，所得全墙比值在 $1$ 与 $4(1+c)$ 之间至给定误差，高门槛或自应力时上界为二。[TwoSidedNorm](proofs/TwoSidedNorm.md) 给每个充分大整数的 $9r$ 个同范数网格上真实反力积分的上下界。上墙积分中的 $1/N$ 在转换回得分时无法直接保留，即使只计正则层。补上跳处静力仍有双边界。用 python3 -B certificates/marked_trace.py、rank_splice.py、marked_work.py、wall_remainder.py 核验。下一步区分正则运动和静力。

36. [ProbeFlow](proofs/ProbeFlow.md) 对任一有限竖移步长，用同一点数、同间距的全局最优性检验所有闭点群，得到竖向体力及其一小邻域的非负路径流。[ProbeWork (2)](proofs/ProbeWork.md) 在实际正则支上逐路扣掉两墙间的速度，得到水平速度越界和未接触阻挡间隙打开两笔费用。单窗误差 $O(h/\tau_*^2)$，在九窗真实损失积分上可直接求和。任意下折次数均可。运行 python3 -B certificates/probe_flow.py。两笔费用尚未同时压小。步长取零时没有开隙费，但允许很大的余切变差。

37. [AnnularPairs](proofs/AnnularPairs.md) 的着色胞元估计和保持重心的短弦接力处理无格匹配的孔边。[WallCalibration](proofs/WallCalibration.md) 的离散压力用两倍贴竖墙斜步、半倍首末排横步，保留角点并以墙速固定刚体项。[OpeningRates (5)–(6)](proofs/OpeningRates.md) 因而给只需正开隙的连续损失上界，不含折点数。系数和短弦上界先定，孔边带随后可任意缩小，再选首段和点数下界。[FillStress](proofs/FillStress.md) 给所有补入行及每点扰动的正权平衡，含同箱及变箱的有号有限比较。运行 python3 -B certificates/opening_rates.py。反向检验仍需控制未接触行的累计开隙。激活时真实平衡可以极大，不可用补入行的有界平衡来替代。

38. [AdaptiveBand](proofs/AdaptiveBand.md) 用局部密度和变带宽射线给孔边短弦收费。[CellWork](proofs/CellWork.md) 在实际截墙胞元上积分，局部删点图补足投影，交错墙深点转给两条斜边和相邻浅点，切向项按系数差收费。[SparseOpenings (1)、(2)、(6)](proofs/SparseOpenings.md) 同时控制正开隙和当前加权间隙总量，允许 $d=o(m^2)$。[LogOpenings (3)](proofs/LogOpenings.md) 使第一深窗和第七宽度分别在 $1\ll Y\asymp n^{b_*/2}$ 的得分段上要求快速开隙贡献，九窗均连续时对数积分至少 $\Omega(\log n)$。运行 python3 -B certificates/cell_work.py 检验散度公式、交错墙符号与预算分配。标量单次张开仍可通过检验，需研究真实接触运动。
39. [ShortObservations](proofs/ShortObservations.md) 从底排的奇偶相位重建速度，容许删去所有长排横边。[ShortExterior](proofs/ShortExterior.md) 的短排两倍权在贴墙斜边用三倍权，相邻两排的一阶矩差按有号速度抵消。[NoLongCost (6)](proofs/NoLongCost.md) 在两类九窗的固定起始段都可不计孔外长排的任何横向开隙，仍须短排、斜边、墙及孔层支付合计 $\gtrsim9z$ 才能全部连续。运行 python3 -B certificates/short_observations.py。反向删除在双短底相位有交替运动，浅带也会失秩。没有推断真实长排弯曲功为零。
40. [TrimRows](proofs/TrimRows.md) 在不计孔外长排横向开隙后，又去掉最贵的 $\lfloor\rho_\gamma m\rfloor$ 条短排。水平墙反射，竖墙端点补射线。$0<\rho_\gamma$ 在固定孔外余量、起始段和匹配精度之后选择。若九窗全连续，舍去低速层后每窗都须有其他项已足够大，或正比例短排同时快速开隙，见 (5)–(7)。运行 python3 -B certificates/trim_rows.py。每排一条间隙的标量量级仍允许后者。
41. [LongObservations](proofs/LongObservations.md) 的一小段短排观测解决底排为短排时的交替障碍，[FastLong (4)–(7)](proofs/FastLong.md) 由此不计外部短排横边，同时允许任意小比例长排不计横边。完整长排横步和两竖墙隙的当前间隙合计 $O_\gamma(1/m)$，只需计 $s'_e/s_e>c_\gamma m Z$ 的这些项。九窗反向检验若只靠它们须有关闭量或至少网格量级的换段，尚未排除接力。运行 python3 -B certificates/long_observations.py。

42. **暂停记录，待审。** [DetourAiry](drafts/DetourAiry.md)、[SampledSlants](drafts/SampledSlants.md)、[BlockRows](drafts/BlockRows.md) 暂存绕孔压力和稀疏长排观测的完整推导。若复核通过，有望将远带横步的相对开隙门槛提高到 $c m^2 Z$，仍留其他费用及整块长排的同步张开问题。不能作已证定理引用。复核清单见 [Pause](Pause.md)。

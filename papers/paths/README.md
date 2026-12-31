# Many genuine jumps for one population · 同一点数下的多次真跳跃

Runxuan Ma · Paper VI and research notes · 论文 VI 及研究札记

[English PDF](paperVI.pdf) · [中文 PDF](paperVI-zh.pdf) · [Shared source · 共用源码](paperVI-body.tex) · [Build from the repository root · 编译说明](../../README.md#building-the-manuscripts)

For the population in the parameter 39 construction of Paper V, the number of genuine right drops is at least a constant times the square root of the population, for all sufficiently large terms of that sequence. The proof uses [a finite extremal inequality](PathBound.md) and [estimates for all competing packings](MovingPeak.md). The [full loss decomposition](WholePeak.md) also gives $\Theta(k)$ jumps larger than $100/k$ in a specified interval, and [the low-peak argument](LowPeak.md) proves continuity at the maximum separation of the high class. The [jump sizes](ScoreSteps.md) have an additional restriction from an induced rotation. In a second, overlapping interval there are $\Theta(k)$ jumps larger than $300/k$ with total size greater than $.29$. The integer certificate, its scope, and replay commands are given below. This is a research manuscript. The global argument has not been verified end to end in Lean.

## Distribution over integer populations · 有跳点数的分布

[九条有跳数列](NineOrbits.md)给出分布下界。充分大的每个 $(X,1.63722X)$ 内都有一个整数 $n$ 使 $J(n)\ge1$。每个充分大的 $(X,2.32802X)$ 内都有一个整数 $n$，其跳幅超过 $c/\sqrt n$ 的真跳点至少有 $c\sqrt n$ 个。到 $X$ 为止有跳的点数至少有 $9\log X/\log(7+4\sqrt3)-O(1)$ 个。仍未知有跳点数的自然密度和无跳点数是否无限。

[窗口两端的成组补位](EndPackets.md)证明精确配对测试只需保留总长 $O(1/k)$ 的高度，余者可用普通最小割补齐。因此在整个有符号费用盒上，配对压力修正 $R_k$ 一致 Lipschitz。闭值和右迹在同一批例外损失之外，长于 $C/k$ 的事件的加权割值误差为 $k^{-2+o(1)}$。这还没有限制同一组割值能覆盖多少得分。[整数检查](../../scripts/peak_paths/end_packets.py)

[Small packets at both moving ends](EndPackets.md) reduce an exact paired minimum to $O(1/k)$ retained height. Conjugation and short moves within slots give components of bounded size independently of the cutoff radius. This gives a uniform Lipschitz bound on the normalized correction including at zero.

[单独补足内部切口](InteriorCuts.md)把配对压力修正对排费用的连续性从对数估计提高到一致的 $1/2$ 次 Hölder 估计。闭值和右迹在同一批例外损失之外，长度至少为 $t$ 的事件的加权割值误差降到 $O(k^{-2+o(1)}+1/(k^2t))$。仍需控制同一割值下的得分变化。[整数检查](../../scripts/peak_paths/interior_cuts.py)

[Isolating individual interior cuts](InteriorCuts.md) gives a uniform square-root bound on the change of the normalized pairing correction on the whole signed fee box. It also gives a rate of approach to a fixed finite list on long events, for both optimal traces.

[自由分配与链尾定位](FreeEntries.md)把两级最优律写成有限个坐标平面内开集的闭包之并。自由项可以同时独立改变，降低这些排的费用后仍能控制压力。每条约化链的末三列开始出现正数后，最多两块内就必须有一块被最小割使用，反向也成立。[精确检查](../../scripts/peak_paths/free_entries.py)

[Independent entries at both maxima](FreeEntries.md) give simultaneous fee perturbations and a finite set of critical values per price direction. At ordinary saturation one mixture of assignments marks a block within two positions at each specified end of every reduced chain.

[两级最优与受力](SecondPrice.md)在去掉总长 $o(1/\log k)$ 的损失区间后，对闭值和右迹做两次有限优化。长事件的加权割值固定到 $o(1/k)$，剩余压力系数属于物理极小点坐标生成域的实代数闭包。任一对角边受力至少为 $c/k$ 的排，在文中平衡条件下也只能有该零维域中的极限分配。更小的力仍然可能影响得分。[有理核验](../../scripts/peak_paths/second_price.py)

[Two successive maxima](SecondPrice.md) give a second pressure coefficient for both traces. A signed perturbation using the acceleration of an algebraic motion restricts every row with a diagonal load of order at least $1/k$ under the stated equilibrium assumptions.

[配对修正的全部极限](LimitProfiles.md)在每组中心上保留空档之间能实际配对的关系。沿子列把修正放大 $k$ 倍后，整个费用盒上都得到有限分段线性公式，其系数属于由物理极小点坐标和 $\sqrt3$ 生成的零维域。[整数核验](../../scripts/peak_paths/limit_profiles.py)

[Limiting paired profiles](LimitProfiles.md) keep the incidences between short and long gaps in the pooled program. Every limiting correction has a finite formula with coefficients in a field of Hausdorff dimension zero. The number of pieces can depend on the extraction.

[高度事件的算术筛选](HeightSieve.md)把时间窗口长按墙距取余，得到 $12k/D+O_D(1/k)$。用物理极小点的零维性筛去至多 $Y^{o(1)}$ 条参数不超过 $Y$ 的普通本原轨道后，两端事件在所有充分大项上相隔至少 $c_D/k$。普通表和墙表在共同的高度邻域内对每个固定分配律都是仿射的。[精确核验](../../scripts/peak_paths/height_sieve.py)

[Height sieve](HeightSieve.md) uses the small set of rational points near physical coordinate sums to separate the two ends of the time window. A positive proportion of the seeds retain both this separation and the total loss of ExtraRows.

[全配对压力比较](AllPairs.md)去掉下述全部回返与间隔假设。在小损失带，排除总长 $k^{-1/2+o(1)}$ 的损失后，两条迹所需的间距总长至多 $k^{-17/2+o(1)}$。另对实得分附近的所有候选表，排除总长 $o(1/\log k)$ 的损失后，最大压力至多高出 $k^{-2+o(1)}$。仍可能有更快的连续下降。[整数核验](../../scripts/peak_paths/all_pairs.py)

[The full paired comparison](AllPairs.md) gives the $O(W/N)$ interpolation error without a return condition or a support bound on the two minimizing tests. It uses synchronized representatives for all the classes given by finite return closure. The exceptional pressure intervals have total length at most $k^{-3/2+o(1)}$.

[互逆尺度回返的有限闭包](ReturnClosure.md)证明，反复补入整数间隔和角度间隔同时容许的中间位置，只需有限多类。每次分割尺度，两边各自都减少初始位置的等价类数。在分界上用两个坐标消除 Pell 回返的歧义。[整数核验](../../scripts/peak_paths/return_closure.py)

[Finite return closure](ReturnClosure.md) bounds an iteration of reciprocal interval tests after extraction. It allows new positions to create further gaps and does not assume a uniform bound on the implied constants through the iteration.

[稠密配对](DensePairs.md)在增长的配对表中同时保持先后、相等和撞墙。给定 $W\le U=o(k)$，若实际压力插值无法达到 $O(U/N)$，则子列上必须同时出现增长的短回返 $j$ 和中间间隔 $v$，且 $|j|v=O(N)$。闭值和严格右迹适用。[整数核验](../../scripts/peak_paths/dense_pairs.py)

[Dense pairs](DensePairs.md) compares growing lists of pairs by bounded lists of differences. Failure of the $O(U/N)$ pressure comparison now requires both a sublinear return to within $O(N/U)$ and a shrinking gap on the reciprocal scale or smaller.

[低区间上的旋转](LowRotation.md)把各行及其费用放在与位置无关的圆周上。常规压力在位置变量上分片仿射。所有有限代价位置都有共同的局部凸方向，在最低代价的两组位置处还可独立移动两组。文中给出远位编码移动的代价。[精确核验](../../scripts/peak_paths/low_rotation.py)

[Rotation on the low intervals](LowRotation.md) makes the row table independent of the sites. The joint maximum has a vertex with doubled coordinates in $\mathbb Z[\sqrt3]$. Coded placements miss these vertices and admit explicit local motions of convexity.

[移动配对](MovingPairs.md)用互为倒数尺度的两段整数位置同时列举配对，去掉下述两项算术限制。对支撑有界、外围量为 $O(1/k)$ 的测试，实际压力插值误差为 $O(W/N)$ 加上次序误差。对所有有限分布，允许按精度细分时，每个压力区间长 $o(1/k)$，闭值和严格右迹都适用。尚不能排除连续损失。[整数核验](../../scripts/peak_paths/moving_pairs.py)

[Moving pairs](MovingPairs.md) removes both return restrictions at accuracy $\epsilon/k$ for every fixed $\epsilon>0$. The argument keeps $O(W/N)$ accuracy for bounded sparse tests with small exterior mass. The three lists are identified even at narrow intervals by transporting one representative and all its relevant lattice differences.

[先汇总再配对](PooledPairs.md)去掉下两项比较中“配对修正至少为 $c/k$”的要求。只保留近处之间的精确配对，再加一行比较近处和远处的剩余总量，即可在放松问题中消去所有大质量的冗余选择。满足两项算术条件时，可对所有有限分布恢复真实配对，比较两条最优迹，并将长事件费用投到固定有限表。[有理数与整数核验](../../scripts/peak_paths/pooled_pairs.py)

[Canceling after pooling](PooledPairs.md) removes the large-correction restriction from both packet results. The single extra balance row gives a uniformly Lipschitz relaxed correction at all tuples. Restoring physical pairs at the finer resolution still uses the two arithmetic conditions.

[跨中心的配对比较](PacketComparison.md)把短时间配对表用于 Pell 插值。满足文中两项算术条件且配对修正至少为 $c_*/k$ 时，闭值和严格右迹除总长 $k^{-1/2+o(1)}$ 的损失外，只需总长 $k^{-3/2+o(1)}$ 的压力区间。两个比较构型不需要有同量级修正。此处取 $U=\sqrt{k/\log k}$。[整数与二次域核验](../../scripts/peak_paths/packet_comparison.py)

[Comparing paired pressures](PacketComparison.md) transfers the finite program between different center tuples. The comparison includes exact wall exclusions and the signed charges of the same law at all three tuples.

[配对时间的整数次序](PacketCuts.md)给出一道算术二择。在配对修正至少为 $c/k$ 的区域，若中心及其共轭没有指定的中间距离和增长回归，每个元组只需有界个凸二次式就能将实际压力确定到 $O(1/\sqrt{k^3\log k})$。允许多个行时间相距 $O(1/k)$。对全部最优中心的算术排除仍有待解决。[整数核验](../../scripts/peak_paths/packet_cuts.py)

[Conjugate pairs on short time intervals](PacketCuts.md) give a bounded list at finer resolution under two arithmetic separation tests. The order rule uses a single diagonal index across all slots and bounded time offsets.

[压力一的坐标集中](WeightedSlots.md)用分段线性权和反射槽位比较，在所有有界损失竞争者中把至少 $(q-1)/2$ 个半列坐标压到 $.0974$ 以下，排除代价最低的左侧一位回归。归一化损失下界由 $.04h$ 提高到 $.311h$，两条最优迹都适用。连续下降的比例仍未知。[有理数核验](../../scripts/peak_paths/weighted_slots.py)

[Weighted row costs](WeightedSlots.md) exclude a one-digit return on a fixed fraction of the sites at pressure one. The bound applies to general angles, coincident limiting rows and both optimal traces. It gives a lower bound on the full loss.

[配对压力修正](CorrectionProfiles.md)把所有中心上归一化的配对修正，统一逼近为同一张有限函数表中的成员。当修正有固定正下界时，除总长 $o(1/\log k)$ 的损失外，最优者的所有长于 $C/k$ 的高度事件都能按固定有限表计价，压力误差 $k^{o(1)}/N$。还给出任意换支下的严格竞争比较。[有理数核验](../../scripts/peak_paths/correction_profiles.py)

[The price of pairing](CorrectionProfiles.md) gives a uniform modulus for the normalized correction and an exact partial-test formula where it is bounded away from zero. It also freezes the ordinary costs of the longer events on both optimal traces outside a small loss cover.

[配对割的稀疏化](SparsePairs.md)给每个固定中心组合保留实际配对，用 $k^{o(1)}$ 个凸二次式的下包络一致逼近压力，误差 $o(1/k)$。若配对影响显著，每个最小割的绝大部分质量都在显式列出的少数整数对上。[整数核验](../../scripts/peak_paths/sparse_pairs.py)包括 251 个指定计分位置。跨中心换支的总数仍需控制。

[Sparse paired cuts](SparsePairs.md) gives a uniform approximation to the physically paired pressure with subpower complexity per tuple and error $o(1/k)$. It preserves the signed charges of a compressed test exactly and controls the order error by prefix sums. The resulting price comparison covers both traces.

[相邻排联合移动](JointRows.md)在原正方形内同时移动若干排，处理得分一阶抵消和微小导数。每个分数水平的接触分量都需要斜边间隙为 $o(B^2)$ 的区段，能选出独立的弦长方程。同排两处双向可动的位置之间必须有双向受阻的位置。两条迹均适用。[核验](../../scripts/peak_paths/joint_rows.py)

[Joint row motions](JointRows.md) gives independent chord equations for the fractional components, including those with vanishing limiting pressure charge. The signed comparison forbids two free vertices on a row without a two-sided obstruction between them.

[分数费用与实际接触](ContactRows.md)把单排的权重还原为各条斜边的荷载。对所选无穷族的大阶，在指定损失带内的受力平衡中，至少一条非整数费用排从头到尾全是承受正压力的接触。它还有一个分数位置在相邻排有间隙上界，自应力时必接触。[整数核验](../../scripts/peak_paths/contact_rows.py)包括 97,200 个反射步和 13,000 个法向位移。

[Individual contact forces](ContactRows.md) identifies the row coefficients of a common minimizing test with loads on actual edges up to a small error. This gives a fully loaded row of noninteger fee and a bound for a transverse gap in the loss band on the thin family.

[两个高度上的路径重叠](OppositeFlows.md)给出与阶数无关的分数费用下界。对所选无穷族的大阶，最优值两条迹的有限行法中，至少 $h/16$ 排有正的非整数费用，且分数质量必须分布在正比例的列上。[整数核验](../../scripts/peak_paths/opposite_flows.py)包括 54,096 组路径和 15,000 张带权无环图。

[Opposite flows](OppositeFlows.md) uses acyclicity where the same capacities serve two intervals. For the thin family this removes the factor $1/h$ in the lower bound on total fractional charge. It also forces splitting in a positive proportion of the columns.

[饱和时的割与分数费用](SaturatedCuts.md)在无穷多条候选轨道上证明，最低价位置的最高压力超过所有整数割费用所能承担的上限。实际配对系数也必须给非整数费用正权重。若配对误差超过单个网格步的固定倍数，还必须在有限表上出现所有最小分配的割都被重合时刻固定的情形，结论有明列的损失例外集。[整数核验](../../scripts/peak_paths/saturated_cuts.py)包括 196 个阶数和 1,479,824 步路径。

[Saturated cuts and fractional charges](SaturatedCuts.md) forces noninteger fees and ties with different first variations on an infinite family. Outside a small loss cover, a discrepancy larger than a constant times one grid step requires a saturated law with zero available length for every internal cut in every minimizing assignment.

[带正负号的跨列复制](SignedCopies.md)给出所有列共同的低损失位置清单。对于在共轭角开集上达到最高压力的支撑式，可以在同一网格中按任意允许顺序复制，得到对两条全局迹的严格比较。同向重复选取同一位置也限制了两排的接近程度。[核验](../../scripts/peak_paths/signed_copies.py)包括 1,744 张 Pell 网格。

[Signed copies](SignedCopies.md) gives a common list of displacements for all the columns. It gives a pressure comparison for supports maximizing on open angle sets and separates the mark times of repeated copies in either trace.

[跳过端槽的代价](EndCosts.md)把一个高度上省去首槽或末槽的代价传到一整段高度，允许负权及并列最优。若配对压力显著超过普通表，单靠另一端的事件碰巧很近无法解释，必须出现同端的定向费用差或端点接近。[核验](../../scripts/peak_paths/end_costs.py)遍历 809,016 次传递。

[Transport of end costs](EndCosts.md) tests the paired pressure using an assignment at a single height. It rules out a nearby event of the opposite kind as the sole cause of a large difference, including ties and signed fees.

[长链中被确定的整排](FixedBlocks.md)证明任意长度的链在每次首列严格上升后都有一排落入固定有限清单。四列的两道阶梯中，未定级的所有可动区间的长度之和严格小于一。相关链接全在低段时，原始四列的平均偏移总和有固定有限个长度严格小于三的覆盖区间，三列的长度上界为一。[整数检查](../../scripts/peak_paths/fixed_blocks.py)包括 1,942,897 组四列标记及 300 个替换不严格的例子。

[Fixed rows on long chains](FixedBlocks.md) propagates earlier levels to a finite list of whole rows. On four columns the undetermined levels of two staircases share a single width budget. It also bounds the original first moments for three and four columns with all links low.

[同一道阶梯的错位排列](ShiftChains.md)将有限清单推广到任意长度的此类链。任何三列链都能通过逐排不降的调整变成这种形式，原来中列每块至少一项落在清单上。[核验](../../scripts/peak_paths/shift_chains.py)包括 160,924 个两端替换检验和 14,112 个前段改动。

[Translated staircases](ShiftChains.md) extends the positive prefix test to any length of a translated chain, and controls the original middle column of a triple. The end replacements need to be simultaneous.

[给两列添加正贡献的前段](PairSteps.md)证明最高压力下，每个等坐标块中至多有一条单列链。两列链的阶梯只有有限多种，允许其他链任意长。两条迹在对数损失带上都适用。计入实际价格时，高段留下的连续修正总共至多相当于每对移动一列一格。[整数和有理检查](../../scripts/peak_paths/pair_steps.py)包括 24,302 组两列和 648,914 次带符号割检验。

[Positive prefixes and two-column chains](PairSteps.md) uses an extra path before the original rows to force every strict step of the pair to occur in a minimizing assignment. The resulting finite list does not require a lower bound on contact loads.

[受力检验所计入的排](ChargedRows.md)给出不依赖最短高度的加权平方误差界。除总长 $o(1/\log k)$ 的连续取值外，权重有正下界的排都距一张固定有限清单 $O(k^{-1/2})$，在得分中可按 $O(1/k)$ 精度直接替换。[整数与有理检查](../../scripts/peak_paths/charged_rows.py)覆盖 867,532 次分配，含 89,924 次边界同位。

[Concentration of charged rows](ChargedRows.md) gives a fixed finite list of row vectors with a weighted squared error. An assignment lemma handles the exact one-step staggering at tied mark times. Small coefficients and center translations remain to be controlled.

[接触力与共同切割](LoadCuts.md)把真实闭最优者的受力平衡转成一个对所有行变化同时成立的有限检验。在真跳处，带符号质量阵列与核心的绝对差之和、配对压力与真实压力之差均为 $O(1/N)$。对数损失带中除总长度 $o(1/\log k)$ 外的连续取值，两项也都至多 $k^{-2+o(1)}$。[有理检查](../../scripts/peak_paths/load_cuts.py)核对线性化、做功与极小极大计算。

[Contact loads and paired cuts](LoadCuts.md) gives one near-minimizing test for every first variation at the given centers. The comparison includes stressed optimizers at true jumps and almost all continuously attained prices in the logarithmic band.

[从其他高度调配切点](ReserveCuts.md)只需在长 $C/k$ 的高度区间上有一个可用宽度为 $w$ 的内部切点。若这一分配比最小值多付 $\epsilon$，真实压力超出普通表的量至多为 $O(1/(Nw)+\epsilon/k)$。不同宽度的代价可以联合积分。临界宽度 $1/W$ 下的带符号整数差只剩有界种选择。[九张网格的整数检查](../../scripts/peak_paths/reserve_cuts.py)核对 89,046 个切点的实际配对。

[Reserving cuts at other heights](ReserveCuts.md) allows near-minimizing assignments to supply conjugate partners. A single wide cut on a short height interval suffices. The comparison with the ordinary table has no logarithmic factors.

[一个网格步的双向恢复](StepRecovery.md)在 $[\eta/\log k,c/\log k]$ 内把真实闭最优与严格右迹的压力误差同时压至 $O(1/N)$，归一化得分误差压至 $O(1/k)$。用水平比较把超出固定截断的原函数尾部送到有计价的端点，保留一项严格压力损耗。在距所选行法的配对规划上限 $O(1/N)$ 内，整个有符号质量阵列与有限排的绝对差之和只有 $O(1/N)$。[整数检查](../../scripts/peak_paths/step_recovery.py)覆盖六张网格。

[Recovery to one grid step](StepRecovery.md) removes the logarithmic factors on the upper side and retains a positive pressure cost for discarded tails. Both comparisons allow every cut to concentrate. The remaining uncertainty still matters for counting jumps.

[配对切割与有界替换](PairedCuts.md)给出[配对规划](PairedProgram.md)在有限网格上的精确对偶。每个切点分配的高度总量必须和它的物理配对相等。去掉变量上限后，最优值仍能由有固定上限的解逼近到 $O(1/N)$，从而严格构造只损失 $O(1/N)$ 的压力与 $O(1/k)$ 的得分精度。[核验](../../scripts/peak_paths/paired_cuts.py)在 9,796 个样本上检查两个次序与有理原对偶等式。

[Paired cuts and bounded replacement](PairedCuts.md) give an exact dual with equal deficits on physical pairs. Uniformly bounded arrays suffice up to $O(1/N)$ in the unboxed program.

[保留实际配对的压力规划](PairedProgram.md)把普通表的单点水平条件换为真实的成对约束。固定中心和行法后只需求解一个线性规划，闭最优与严格右迹的压力比较误差两边都为 $O((\log k)^2/N)$，允许全部槽位同时集中。每排只通过一个带符号权重进入规划。规划规模随网格增长。[有理核验](../../scripts/peak_paths/paired_program.py)包括反射、组内步长分配和原对偶证书。

[The pressure program with physical pairs](PairedProgram.md) has a two-sided pressure error $O((\log k)^2/N)$ for every cut pattern. The upper bound uses arbitrary near optimizers and the lower bound constructs strictly feasible square packings. The number of supporting quadratics can depend on the grid.

[最优角面内的同步取整](FaceRounding.md)对可移动中心引入实数多面体。任一点经过有界步取整，就能在压力损失 $O(1/N)$ 内给出严格竞争者。扣除总长度 $o(1/\log k)$ 的得分区间后，有限表最高压力超出门槛的量至多 $k^{o(1)}/N$。反向误差小时，得到分段二次最低价格、分段仿射中心及端面例外。[精确核验](../../scripts/peak_paths/face_rounding.py)含同时取整与投影。另已修正 [PellComparison §3](PellComparison.md) 统一选取截断半径时的量词，按有限套界分别分组。

[Simultaneous rounding](FaceRounding.md) allows arbitrary real shifts in the signed space subject to break margins. Each rounded tuple gives a strict comparison. The opposite pressure error still matters in applying the quadratic prices to both traces.

[墙上的切点](WallCuts.md)在全部槽位同时集中的情形也给出实际压力上界。限制切点后，只需改变两端的收费，因而相对原表的上界误差统一为 $O(1/k)$。若超过 $W/N$，发生影响的端点必须靠近另一不同高度事件。[整数检查](../../scripts/peak_paths/wall_cuts.py)对带负权和同时刻的表逐个验证最小割。

[Wall cuts](WallCuts.md) bound the actual pressure by a restricted table up to $O((\log k)^2/N)$. Its difference from the ordinary table comes from at most two charges per height. This includes both optimal traces and allows concentration in all slots.

[压力门槛上的最低价格](PriceCurves.md)给出与角度和价格系数无关的有限条曲线，覆盖固定表的最优价格。连续部分满足统一的幂次估计。允许所有表相互竞争时，最小损失在相邻有效顶点压力之间仍为凹函数。结合严格构造，在原问题中将除总长 $o(1/\log k)$ 外的损失定位到这些压力的单侧邻域。尚未控制邻域内的连续下降。[有理检查](../../scripts/peak_paths/price_curves.py)含换支情形。

[Price at a pressure threshold](PriceCurves.md) separates the continuous increase and the jumps of the finite model. A common envelope over competing tables is concave between active vertex levels. The comparison with both actual traces includes errors on each side of the pressure threshold.

[原间距上的行比较](LocalRows.md)直接移动一段相邻顶点，平衡另一条斜向的边长变化。对闭最优值和严格右迹，小损失价格表可同时满足切割值条件和这组新不等式。单列链的均值在所需精度内可以取整数。多列链若仍有分数行，按价格方向取的最后一行必有正权重，且非整数项只组成长度一或二的等值凹口。[有限检查](../../scripts/peak_paths/local_rows.py)包括仍允许连续变化的两列例子。

[Local row comparisons](LocalRows.md) balances the squared edge lengths along a diagonal run on the actual grid. The resulting restrictions on the mean-offset price can be imposed together with the finite cut-vector conclusion.

[远端质量的得分与变高度检验](RemotePrices.md)处理归一化损失 $O(1/k)$ 时的全局竞争者。改变切割高度给出必须付出的分散质量代价，带符号的集中质量按实际共轭位置计分。固定有限行且共轭轨道互不重合并避开各站点时，第二个线性规划精确给出从下方逼近该行分布最大压力的最低损失，精度达到原距离和的 $k^{-2}$ 尺度。附[有理数核验](../../scripts/peak_paths/remote_prices.py)。逼近仍未解决有限网格上的真跳问题。

[Remote mass prices](RemotePrices.md) gives an all-packing bound using shorter pressure tests. At the full pressure of a finite regular row list it also proves a matching limiting price via a linear program that records the two sides of every simultaneous transition.

[逐列取整与精细价格](BandMinima.md)证明在每条物理带中独立选择最低价格的整数位置后，连续两列的步长只能是 $T$ 或 $T+1$，其他列之间至少留出 $ck$ 步的余量。这些取整同时给出参考间距上的可行构型。归一化损失为 $O(1/k)$ 时，真实中位标号只差有界步数，全部列的联合选择数为 $k^{o(1)}$。[整数检查](../../scripts/peak_paths/band_minima.py)包括价格并列的情形。

[Independent diagonal minima](BandMinima.md) proves a fine-scale price bound, including second moments of local offsets, and a two-step rounding rule valid at ties.

[分数行的供给预算](PathSupply.md)证明对阶数充分大且 $4\mid h$ 的普通本原种子，最低价格位置的最大压力 $D_*<0.446$。利用下降区间的两种密度、网络流的整数性和反射路径的共同次序，同时限制大于一与小于一的行权重。[有理证书](../../scripts/peak_paths/path_supply.py)检查了 27 种轮廓的 774 个端点。此界仍允许连续下降。

[Fractional row supply](PathSupply.md) gives the upper bound $0.446$ for the four-block pressure, including the positive-part relaxation on the shortened slots. The two row budgets also apply to arbitrary disjoint descent intervals.

[最优面上的实际移动](FaceMotion.md)把各链共同平移的影响写成整数位移的线性函数，压力误差为 $O(1/N)$。在归一化损失 $[\eta/\log k,c/\log k]$ 中，去掉总长 $O(W^{-\xi}/\log k)$ 的区间后，有限表最高压力超过实际要求的部分至多为 $O(W^{1-\xi}/N)$，其中 $W=\sqrt{k/\log k}$ 且 $\xi>0$。给出了长区间上切割向量的有限选择及其价格精度。附[整数核验](../../scripts/peak_paths/face_motion.py)。

[Motion along angular faces](FaceMotion.md) isolates the linear effect of free integer translations on the maximum table pressure and controls the one-sided pressure deficit using cheaper simultaneous rotations.

[切割权重的有限性与稳定性](CutValues.md)证明固定有限表中，即使允许行质量自由变化，所有局部最大压力的切割权重向量也只取有限多种值，与各段的正长度无关。增加一道仿射价格约束后，这些向量至多落在有限条曲线与有限个点上。对全部行质量取最优后的压力仍是分段仿射函数。实际小损失最优者的角度距某个最优面至多 $O(\sqrt{\log k/k})$，仍须控制面内运动。附[有理例子](../../scripts/peak_paths/cut_values.py)。

[Cut values and stability](CutValues.md) proves a finite list of cut vectors at all local pressure maxima, a linear error bound for the row laws and angular localization to maximizing faces for both global traces. The list works for all positive lengths on a given order region.

[单位密度插值](UnitDensity.md)将成对估计的误差从 $O((\log k)^2/(N\Delta^3))$ 改进到 $O((\log k)^2/(N\Delta))$。若误差超过 $W/N$，其中 $W=\sqrt{k/\log k}$，几乎所有高度的每个最小切割都须把内部切点夹在短小区间中。相应的整数中心带符号之差各只有 $O((\log k)^2)$ 种取值。仍可能有整组共同平移。[插值检查](../../scripts/peak_paths/unit_density.py)包括跨端点的情形。

[Unit density](UnitDensity.md) improves the spread exponent to one. A pressure excess above the physical displacement scale forces narrow cells at almost every cut height and exact integer relations on the graph of close rows.

[Pell 整数比较](PellComparison.md)把同一物理带内的整数位移缩短，同时放大各链的共轭角度差。在归一化损失 $[\eta/\log k,c/\log k]$ 内，去掉总长 $k^{-1/2+o(1)}$ 的得分损失区间后，剩余最优值和严格右迹只需总长 $k^{-8+o(1)}$ 的间距区间覆盖。第 5 节还给出了同组高分构型的相位限制。仍须控制保留区间内的快速连续下降。[整数核验](../../scripts/peak_paths/pell_comparison.py)包括 596 张网格。

[Pell comparison](PellComparison.md) proves a joint cover in separation and score, and a bound on angular projections for all cheaper tuples in a group. The odd shifted exponents in §6 supply infinitely many distinct seeds for the comparison. A genuine jump on each of these orbits remains to be proved.

[物理极小点集的零维定理](ZeroDimension.md)进一步证明上盒维数为 **零**。距最低值 $r^2$ 以内的点只需 $\exp(O(\sqrt{\log(1/r)}))$ 个边长 $r$ 的小方格覆盖。对任一固定普通本原偶数阶，全部列共同选择物理带的可能数为 $k^{o(1)}$。若每条链的共轭相位还限制在长 $O(\sqrt{\log k/k})$ 的区间，实际整数中心的组合也只有 $k^{o(1)}$ 种。附[四次多项式与地址逆序的精确检查](../../scripts/peak_paths/zero_dimension.py)。

[Zero box dimension](ZeroDimension.md) gives a subpower count for all physical band choices jointly. Four separated near contacts of the rescaled potential determine a long suffix of the address of a small interval.

[得分势极小点集的空缺](PorousMinima.md)证明 $\Phi$ 的极小点集上盒维数严格小于一。每个足够小的尺度上，距极小值在该尺度平方以内的点也有定量覆盖估计。[实际物理带的计数](PhysicalBands.md)给出 $P_m=\ell\Phi(\pi(m+1/2))+O(\log k)$。因此有界损失的中位标号只占 $O(k^{1/2-\gamma})$ 条物理带，其中 $\gamma>0$。这给单个中心的计数省去一个幂次，多列同时移动仍需处理。

[Porous minima](PorousMinima.md) proves a dimension bound for the physical minimum set. [Physical bands](PhysicalBands.md) transfers it to the discrete score with a logarithmic error and counts possible centers in an arbitrary conjugate interval.

[成对横边与切割的集中](PairedTests.md)把有限网格压力上界的误差压到 $O((\log k)^2/N)$，除非每个槽位的最优检验亏量都集中在不同链几乎重合的行之间。只要一个槽位保留一段正长度、正亏量的区间，估计就成立。附[有理插值检查](../../scripts/peak_paths/paired_tests.py)。

[Paired tests](PairedTests.md) bounds the pressure error in terms of the spread of a minimizing test. The estimate includes finite angles approaching the endpoints of gaps.

[有限行的实际得分](PricedRows.md)把归一化损失在 $[\eta/\log k,c/\log k]$ 的最优者限制到宽度 $O(k^{-15/2}\sqrt{\log k})$ 的间距窗。记录实际整数中心和有限行的平均偏移后，距离和误差为 $O(\log k/k^2)$。证明使用[有限角度上的双向压力比较](GridPressure.md)，对上界保留真实网格的行序。尚未排除平均偏移和换支填满全部分数。

[Finite row prices](PricedRows.md) localizes all the optimal values at logarithmically small losses and gives a first moment correction to the price, using [pressure at finite angles](GridPressure.md). This includes strict traces.

[边墙上的采样](WallSampling.md)处理不同链在极限中共轭相位重合的情形。对 $4\mid h$ 的普通本原偶数阶且 $h>4$，归一化损失不超过 $c/\log k$ 的全部竞争者有同一个可精确刻画的最大极限压力。达到该压力时，极限中发生分裂的行数有统一上界。[整数检查](../../scripts/peak_paths/wall_sampling.py)覆盖两种奇偶性。这仍允许压力附近的连续下降。

[Sampling the walls](WallSampling.md) identifies the limiting maximum pressure at small loss even for coincident limiting conjugate orbits. It also controls the number of fractional entries and the intermediate tails at equality.

[第二相位中的物理分离](SecondSeparation.md)证明，$4\mid h$ 且归一化损失至多 $c/\log k$ 时，不同链的共轭行即使在有限网格上也相距超过 $3k$ 步。关键是平均距离势在另一条对角线上的严格导数符号。附[整数区间证书](../../scripts/peak_paths/transverse.py)。

[Physical separation in the second phase](SecondSeparation.md) excludes close conjugate rows of distinct chains at small loss by a transverse derivative estimate and the arithmetic of the phase classes.

[最大压力的有限化](FiniteProfiles.md)给出一个只依赖于种子的行数上界。在共轭轨道互不重合的类中，计算压力上确界只需有限个紧集上的多项式优化，给定代数的第一相位后该值也是实代数数。证明还把接近等号时的全部小尾之和控制在压力亏损以内。

[Finite profiles](FiniteProfiles.md) reduces the supremum over separate orbits and arbitrary summable columns to finitely many compact polynomial problems. It gives a linear bound for the small tails in terms of the pressure deficit.

[有序压力的有限网格构造](ImplementRows.md)证明，当不同链的共轭相位轨道互不重合时，可用这些位置的最低极限代价实现严格小于有序压力上界的每个正值。行与格点重合可通过重排消去。不同轨道的重合在上述边墙采样的范围内已经处理。附[横边和反射检查](../../scripts/peak_paths/implement_rows.py)。

[Implementing the pressure table](ImplementRows.md) gives a converse to the signed test at the minimum price for separate conjugate orbits. At a positive excess the pressure must saturate or two of these orbits must coincide.

[共轭相位的有序切割](OrderedPressure.md)给出有限行压力检验的精确最优值。沿相邻间隙的次序不可忽略。在 ExtraRows 的 $t(1)$，每个有界损失竞争者至少有 $q-2$ 个相邻中位标号的推进量等于 $T+O(1)$。附[整数检查](../../scripts/peak_paths/ordered_pressure.py)。这里检验的是上界，尚未计为新增真跳。

[Ordered cuts](OrderedPressure.md) computes the optimum of a signed pressure test. The nonnegative version is a flow through consecutive slots with nondecreasing times. The bound controls actual median links as well as the limiting gaps.

[有限网格上的修正](FiniteRecovery.md)将实际中位标号的得分误差压到 $O(k^{-3/2})$。若 ExtraRows 的窗口无真跳，最优者必须使用至少 $c\sqrt k$ 组不同的中位标号。证明利用[成对横边的有限步修正](PairedCorrection.md)，附[整数检查](../../scripts/peak_paths/paired_correction.py)。

[Finite recovery](FiniteRecovery.md) bounds the score error by $O(k^{-3/2})$ in the original distance sum, using [bounded propagation of paired corrections](PairedCorrection.md). This counts how many different placements would be needed for a continuous decline.

[从远离峰心的质量收回间距](PressureRecovery.md)证明所有有界损失的全局最优者及逼近严格右迹者，其归一化得分损失都等于实际中位标号的价格之和加 $o(1)$。如果弥散质量会造成首阶损失，就能在严格更大的间距上恢复这部分得分。还须控制最优中位标号的移动和同分换支。

[Pressure recovery](PressureRecovery.md) gives a two-sided score identity at the actual median indices by constructing a strictly better competitor whenever a positive part of the normalized loss would come from distant mass.

[实际位置与对角步代价](PhysicalPrices.md)证明共轭标号与所有中位标号至少相距 $ck$ 步，并给出 $O(\sqrt k)$ 步内的二次得分公式。即使指定两种极限相位，$t^0$ 处的可行构型仍能产生最低代价以上的任意固定损失。

[Physical separation and price variation](PhysicalPrices.md) separates conjugate indices from all high-score medians. At the reference spacing every fixed excess over the minimum limiting cost is feasible with both limiting phases prescribed.

[相位的最低代价](DigitPrices.md)把两条轨道合在一起，得到 $2+\sqrt3$ 进制中整数数字的显式正定二次型。固定首半圈相位后可在 $t^0$ 达到这个最低代价。有界代价下这些数字只有有界多个非零项，所有最低代价之和的闭包可数。每个偏离两主位置的相位至少要多付 $1/15$ 个归一化单位。更大间距的实际代价可能高于此下界，仍需控制该差额。

[Minimum phase prices](DigitPrices.md) computes the least cost at every prescribed limiting placement and proves a uniform price gap outside the two principal positions. The [exact digit check](../../scripts/peak_paths/digit_prices.py) includes the single horizontal step and the short induced rotation.

[两条可数旋转轨道](PhaseCodes.md)限制了所有偶数阶普通本原轨道的高分竞争者。在间距至少 $t^0$、得分损失至多 $C/k$ 时，首半圈中位标号的归一化坐标只能趋向两条可数轨道上的点。给定 $C$ 时，全部极限的闭包有零上盒维数。每个网格上的候选标号数从 $\asymp k^2$ 降到 $O(k(\log k)^{C'})$。另一维相位仍会影响最大间距。

[Two countable rotation orbits](PhaseCodes.md) restrict all competitors within an arbitrary fixed multiple of $1/k$ of the reference optimum on every primitive even ordinary orbit. The proof combines an [exact affine test](../../scripts/peak_paths/phase_codes.py) with a quantitative estimate on finite grids.

[三排支撑的排除](ThreeRows.md)给出了新的无跳判据。存在绝对常数 $L_*,\epsilon_*>0$，若某个全局最优构型在宽度 $L_*t$ 的竖条中全部落在距上下墙之一至多 $(\sqrt3+\epsilon_*)t$ 的范围内，则该间距没有真跳。允许最近墙一排任意离墙与断开。证明对每个断口比较缺少的刚性约束和新增的支撑，再用严格转角排除取等的局部图形。尚未从点数和间距单独推出所需的深度界。

[Three rows](ThreeRows.md) rules out rigid crossings of long passages up to some absolute depth strictly greater than $\sqrt3$ in separation units. It covers short, disconnected chains of sites near the wall and arbitrary gaps between them.

[近墙接触链的长度上界](WallChains.md)允许近墙点离墙。在深度刚超过 $\sqrt3$ 的严格转弯长链和墙之间，最近墙一排的连续接触长度有绝对上界。结合下一条可知，任何这样的长刚核都必须反复断开近墙接触，并在不同的接触分量中反复离墙。

[Breaking the wall row](WallChains.md) bounds every chain of contacts along the near-wall row even when some of those sites are strictly off the wall. This forces many separate components along a putative long passage.

[第三排的离墙条件](WallPins.md)处理深度刚超过 $\sqrt3\,t$ 的情况。存在绝对常数 $L_0,\epsilon_0>0$。若在宽度 $L_0t$ 的竖条中，点到上下墙的较短距离都不超过 $(\sqrt3+\epsilon)t$，其中 $0<\epsilon\le\epsilon_0$，则真跳处的每个全局最优构型、每个刚核都必须在条内有点离最近水平墙的距离属于 $(0,10\epsilon t]$。即使允许沿墙留任意空隙也成立。

[The third row](WallPins.md) forces points strictly off the wall at depth $O(\epsilon)$ in every sufficiently long substrip of a rigid passage of depth at most $\sqrt3+\epsilon$ in units of the separation. This applies to arbitrary packings and allows unequal gaps in the wall row.

[短通道长度界](ShortPassages.md)把两排通道的排除宽度降至 $13t$。在宽 $qt$ 的闭竖条中，$13\le q<1/t$ 为整数时，每个刚核至少有 $q-12$ 个点离两条水平墙都严格超过 $\sqrt3\,t$。横条同理。结合[支撑点计数](../square/J120-support-zh.md)和[整数核验](../../scripts/check_j120_layers.py)，得到 120 点在 $0<t\le 1/24$ 上没有真跳跃。

[Short passages](ShortPassages.md) gives a width of 13 in separation units. For an integer width $q\ge13$ strictly below the side length, at least $q-12$ sites in each rigid core must go strictly deeper than $\sqrt3$ in each full-height strip. This excludes jumps for 120 sites through $t=1/24$.

[Wall contacts and corners](WallRoots.md) applies to all global optimizers for $n\ge120$ at every positive feasible spacing. Each site within one spacing of a wall has a contact path of strictly decreasing depth to that wall. In an open unit quarter disk a missing corner forces two unit neighbors, one on each incident wall.

[墙边接触与角点](WallRoots.md)给出全间距的定量向外力和角点二择。结果从 120 点起适用，包含参数二数列从 120 点开始的每一项。[有理数程序](../../scripts/peak_paths/wall_roots.py)核验稀疏区的得分比较和稠密区的梯度界。

[两排支撑的排除](TwoRows.md)给出一个不需要晶格假设的无跳判据。若有宽度 $10^5t$ 的竖条，某个全局最优构型在其内的点全部距上下墙之一至多 $\sqrt3\,t$，则 $t$ 不是跳跃点。证明先用刚性所需的约束数迫使连续两条边都有等边三角形支撑，再由严格转弯得到矛盾。这个条件取决于真实构型。

[Two rows](TwoRows.md) rules out rigid crossings of two passages of depth at most $\sqrt3$ at unit separation. It includes equality, with an absolute length bound and no assumption on the orientation or the size of a possible jump.

[一个格距的损失规律](OneStep.md)在 $d=\sqrt3nt^2/2-a_*\to0^+$，$t\log n=o(d^2)$ 时，确定了每个长度为 $t$ 的对数间距区间内，扣掉角点缩放后剩余得分损失的首项。以此首项为单位，所有局部极限 $B$ 满足 $B(x+1)=B(x)+1$。长度 $0<u\le1$ 的增量介于 $1-p(1-u)$ 和 $p(u)$ 之间，$p(u)=2\sqrt{u-u^2/4}/\sqrt3$。下界至少为 $u/3$。这里合计了真跳与连续损失。

[One lattice step](OneStep.md) gives the limiting excess loss on every full step near the transition and two-sided bounds on every fractional step. The comparisons are by moving triangular patches in one direction and inserting staggered columns in the other.

[两处楔形切口](WedgeOpening.md)给出边中点刚接通时的单跳上界。记 $a=\sqrt3nt^2/2$，$r=(a-a_*)_++t\log n$。在 $a\le a_*+c$ 上，任一真跳的跳幅至多为 $C n^2(t^2 r+t r^{5/2})$。在 $|a-a_*|=O(t\log n)$ 内，这给出 $O(\sqrt n\log n)$。证明使用[局部势带的三角形与墙边估计](MidpointStrip.md)，保留全部点并切断两处通道，最后对构型整体严格增距。尚不能排除更小的跳跃。

[Opening the passages](WedgeOpening.md) reduces the upper bound on each jump where the four corner regions first meet. The proof includes a fixed-population replacement in a [strip along one wall](MidpointStrip.md) and uses no global alignment assumption.

[单缺口的径向权重](RadialVacancy.md)给出平移编号的强固性判据。只要有一个无重号、无平局的内部平移相位，使相邻标号间距全不超过 $\sqrt3$，就能排除非平凡的平方可和单缺口重排。这个结论与平行分支的 [MoveHole](https://github.com/RunxuanMa/dyadic-separation/blob/9c330cc/papers/bulk-jumps/proofs/MoveHole.md) 独立得到。尚未排除每个可用相位都有长边的情况。

[Radial weights for one vacancy](RadialVacancy.md) gives a direct proof for all translated injective labels under the bond bound. The proof uses [a face inequality](../../scripts/peak_paths/radial_areas.py) and [a two-point estimate on the ring](../../scripts/peak_paths/radial_sectors.cpp).

[两个极限相位](TwoLimits.md)求得参数 23 的四原子跳幅极限 $k\Delta F_n\to 23 c_1(2-\sqrt3)/16=.21091503\ldots$。此跳占去其后宽度 $\asymp k^{-7}$ 的初始窗口内全部首阶损失。对同一普通参数带中其余偶数阶，该初始窗口的总损失为 $o(1/k)$，包括起点可能有的跳幅。证明用到[长接触链判据](ContactStrings.md)、[二次域证书](../../scripts/peak_paths/two_limits.py)和[双点构造核验](../../scripts/peak_paths/two_site.py)。

[Two limiting return coordinates](TwoLimits.md) gives the exact leading jump size for the four-site spacing at parameter 23. It also shows that all higher even orders in the ordinary strip lose only $o(1/k)$ on an initial interval of comparable width. [Contact strings](ContactStrings.md) gives a necessary condition on any rigid core and a test for membership in the right trace.

[六行构造](ExtraRows.md)把下述损失定理推广到按范数统计占正比例的本原轨道。取偶数阶 $h$ 充分大，$0<1+\sqrt3-2\sqrt3/(\sqrt3 h-b)<1/1500$。每条轨道先令网格趋大，在宽度 $\asymp_{b,h} k^{-7}$ 的区间内有 $\asymp h^3/k$ 的得分损失，比较常数与阶数无关。[整数核验](../../scripts/peak_paths/extra_rows.py)覆盖 361,268 段窗口。这里尚未得到新轨道的真跳计数。

[Six extra rows](ExtraRows.md) proves a loss comparable to $h^3/k$ for a positive proportion of primitive orbits ordered by norm. The comparison constants in this iterated limit are independent of the order $h$.

[偶数阶相位回归](EvenReturns.md)和[间距上界](ThinPressure.md)对无穷多条不同轨道给出统一结果。每条轨道上有两个相距 $\asymp k^{-7}$ 的内部间距，最优值之差为 $\Theta(1/k)$，右端换成严格可行者的上确界也有同样的量级。尚未分离连续下降与跳跃的份额，因此不计入上述九条数列。[整数核验](../../scripts/peak_paths/even_returns.py)覆盖五种阶数的三十张网格。

[Even returns](EvenReturns.md) and [the bound at high score](ThinPressure.md) give a common induced rotation and a path inequality at unbounded even orders. On an infinite family the loss is of order $1/k$ on an interval of width of order $k^{-7}$, for both the closed and the strict comparison at its right endpoint.

[参数 2 的整数网格](TwoMesh.md)比较半整数满网格与孔区的整数网格。令 $b=1-\sqrt3 n/(2m^2),\ g=m-\sqrt3 r/2$。在 $b\to0^+$ 和 $g\to0$ 时，$bmg$ 的有限极限恰为 $(x^2-3y^2)/4$，其中 $x$ 为奇数。对任意固定 $H<1$ 及有界的 $E$，满足 $|mg|\le H$ 且 $1/(m-Eg^2/2)$ 有真跳的候选宽度每项至多一个，奇数指数只可能为负错配，偶数指数只可能为正错配。这不限制其它网格或一个窗口内的真跳次数。[整数核验](../../scripts/peak_paths/two_mesh.py)

[Integer grids on the orbit of parameter two](TwoMesh.md) classifies bounded-cost grids of either sign and gives sharp norm bounds as the hole shrinks. It also gives explicit simultaneous choices for the fixed positive hole results of Paper VII.

[断开的水平排与配对路径](BrokenRows.md)把参数 $2$ 数列的端点无跳区间扩到 $[T_n-c n^{-23/16},T_n]$。在更宽的 $T_n-t=o(n^{-17/12})$ 范围内若有真跳，水平接触功即使集中到方心也至多为 $2bB_y+o(1)$，斜向接触至少承担 $2B_x-o(1)$。在 $D=O(k^{1/8})$ 内排除了 $B_y\to0$，更大缺额仍可能以很小的竖向力传递斜向功。[有限检查](../../scripts/peak_paths/broken_rows.py)不参与一般证明。

[Broken rows](BrokenRows.md) uses a second lattice path and counts the diagonal forces near breaks. It excludes true jumps up to a distance $c n^{-23/16}$ below the packing endpoint on the parameter-two sequence. The work estimate holds even for contacts concentrating at the center.

[方心受力](CentralRays.md)给出了参数 $2$ 数列在更宽范围内可能出现真跳的必要条件。若 $T_n-t=o(n^{-17/12})$ 处发生真跳，则任一最优构型的每个非负平衡应力至少有四分之一的归一化接触功集中到方心。方心的极限受力只沿六条射线传递，穿过方心的竖向力还会提高这个比例的下界。尚未排除这种受力。

[Central forces](CentralRays.md) proves concentration of at least a quarter of the contact work and a six-ray restriction on the stress at the center for a possible jump at distance $o(n^{-17/12})$ below the endpoint on the parameter $2$ sequence.

[横截力和位移估计](TransverseWork.md)把参数 $2$ 的端点无跳区间扩大到 $[T_n-c n^{-29/20},T_n]$，其中 $c>0$ 为固定常数。任何真正跳跃的容量缺额必须至少为 $c' n^{1/20}$。证明在每条斜线上控制横向接触所做的功，在中央横带只要求两条边界上的单侧竖向位移界。仍需处理距端点更远的间距。

[Transverse work](TransverseWork.md) gives a larger endpoint interval without genuine jumps for the parameter $2$ sequence. Its proof controls the work on contacts crossing each line by the largest projected error along that line.

[增长缺额下的无跳区间](WideExclusion.md)进一步证明，取 $M+\sqrt3 k=(1+\sqrt3)(2+\sqrt3)^j,n=(M+1)(k+1)/2$。对任意固定 $C>0$，每个充分大的数列项都在 $[T_n-Cn^{-37/25},T_n]$ 连续。任何可能的真跳都必须同时满足 $n^{37/25}(T_n-t)\to\infty$ 和 $\sqrt3 nt^2/2>a_*-O(n^{-1/2}\log n)$，后一条来自[边中点定理](../square/MidpointTransition.md)。两者间仍有极限长度为正的 $t\sqrt n$ 范围，尚未取得 $J(n)$ 的统一上界。

[Growing jump-free interval](WideExclusion.md) extends the endpoint exclusion below to every fixed multiple of $n^{-37/25}$. The quantitative proof includes the angle bound for the dividing curve and the contribution of every possible force concentration in the central band.

[参数 2 的端点无跳区间](DiagonalWork.md)向反方向给出限制。令 $M+\sqrt3 k=(1+\sqrt3)(2+\sqrt3)^j$，$n=(M+1)(k+1)/2$。对任意固定 $C>0$，每个充分大的数列项在 $[T_n-Cn^{-3/2},T_n)$ **没有真跳**，包括任意贴近端点的间距。证明对受压部分控制所有构型的横截接触力，未受压部分用[最优得分和中央横带](CentralWork.md)，任意靠近端点的部分用[有限网格排除](RegularLevels.md)。这仍未给出整个可行区间上的 $J(n)$ 上界。

[Endpoint exclusion on the orbit of norm minus two](DiagonalWork.md) rules out every genuine jump with bounded capacity deficit on that orbit. It includes all arbitrarily small distances below the true endpoint. This leaves open the jump count at smaller spacings.

[Nine orbits](NineOrbits.md) includes two new jumps just $\Theta(k^{-7})$ short of the actual packing maximum, on different orbits with parameters 26 and 44. The proof uses [localization of strict improvements](StrictLinks.md) and a [three-site construction](ThreeChain.md) with [rational checks](../../scripts/peak_paths/three_chain.py). The two jumps disappear into the packing endpoint in the scaled limit.

[Seven orbits](SevenOrbits.md) gives a population with a genuine jump between $X$ and $2X$ for every sufficiently large $X$. The new [nine-site result](NineSites.md) uses [a load inequality](NineLoads.md), [transport on nine gaps](NineTests.md), [bounds on all competitors](NineGrid.md) and [two matching constructions](NineBuild.md). Its parameter is 47, shared with a different orbit.

[Six orbits](SixOrbits.md) adds parameter 50 to the five below. The [five-circle certificate](FiveTests.md), [global upper bound](FiveGrid.md), [matching construction](FiveBuild.md) and [score comparison](FiveSites.md) give a square-root jump count despite a forced site at a corner.

[Five orbits](FiveOrbits.md) gives these population counts. The new square-root bound at $M+\sqrt3 k=3\sqrt3(2+\sqrt3)^j$ uses [analytic tests on three layers](LayerTests.md), [a sharp separation estimate](SixGrid.md) and [the actual score comparison](SixSites.md). It allows a continuous split at one of the six sites. An [integer replay](../../scripts/peak_paths/six_sites.py) checks the arithmetic and sample cut identities.

## 结论

沿论文 V 的同一条序列
$$
 M+\sqrt3 k=(3+4\sqrt3)(2+\sqrt3)^{2j},\qquad n=(M+1)(k+1)/2,
$$
有绝对常数 $c>0$，使得对一切充分大的 $j$，
$$
                              J(n)\ge c\sqrt n .
$$
因此 $\sup_n J(n)=\infty$。这里每一项都在同一整数点数下计数。尚未由此推出 $J(n)$ 沿全部自然数趋于无穷，或所有充分大的点数都有跳跃。

[有真跳的点数分布](Populations.md)把平方根下界推广到上式的指数取遍所有非负整数，补入 $k$ 为奇数的情形。因此每个充分大的 $(X,(7+4\sqrt3)X)$ 都含有一个点数，其跳幅大于 $270/\sqrt n$ 的跳点至少有 $c\sqrt n$ 个。到 $X$ 为止已保证的这种点数至少有 $(\log X)/\log(7+4\sqrt3)-O(1)$ 个。模 $2^d$，这条数列所到达的剩余类占比趋于 $25/96$。剩余类的占比不等于有跳点数的自然密度，后者仍未知。

[Population counts](Populations.md) extends the square-root lower bound to both parities of the Pell exponent. Every sufficiently large $(X,(7+4\sqrt3)X)$ contains such a population. The note gives the exact count of residue classes hit modulo powers of two, with a limiting proportion of $25/96$. This does not determine the density of populations with jumps.

[双原子跳跃](TwoAtoms.md)在原格间距以下，给出参数 11 和 23 的两列新点数，每列充分大的项都有一次真跳跃，跳幅分别超过 $.12$、$.15$，并求出跳幅极限。与参数 39 合并，到 $X$ 为止有真跳的点数至少为 $3\log X/\log(7+4\sqrt3)-O(1)$。每个充分大的 $(X,5X)$ 内至少有一个这样的点数。模 $2^d$（$d\ge7$），三列合计恰好到达 $85/128$ 的剩余类。这个比例只计算到达的剩余类。

[Two-atom jumps](TwoAtoms.md) gives two more families of populations, with individual jumps tending to positive constants. Together the three orbits give at least $3\log X/\log(7+4\sqrt3)-O(1)$ populations with a jump up to $X$ and at least one in each sufficiently large $(X,5X)$. They reach exactly $85/128$ of all residue classes modulo $2^d$ for $d\ge7$.

[四条有跳数列](FourOrbits.md)再加入参数 47，并在参数 23 的同一个点数下给出第二处显式真跳跃。记 $A_r(X)$ 为不超过 $X$ 且 $J(n)\ge r$ 的点数个数。得到
$$
 A_1(X)\ge\frac{4\log X}{\log(7+4\sqrt3)}-O(1),\qquad
 A_2(X)\ge\frac{2\log X}{\log(7+4\sqrt3)}-O(1).
$$
每个充分大的 $(X,3X)$ 内至少有一个点数发生真跳跃，每个充分大的 $(X,10X)$ 内至少有一个点数发生两次真跳跃。四列合计恰好到达 $117/128$ 的模 $2^d$ 剩余类（$d\ge7$）。[所有极限层级](AllLevels.md)按参数界统计互素初值，证明有极限下降的轨道占比趋于 $\log 2/\log(2+\sqrt3)$。极限下降与有限网格的真跳跃须分开论证。

[Four orbits](FourOrbits.md) adds parameter 47 and a second explicit jump at the same populations for parameter 23. This puts an integer with $J(n)\ge1$ in every sufficiently large $(X,3X)$ and one with $J(n)\ge2$ in every sufficiently large $(X,10X)$. The four orbits reach exactly $117/128$ of all classes modulo $2^d$ for $d\ge7$. [All signed levels](AllLevels.md) classifies the limit problem and counts its drops by seed norm. This count concerns primitive orbits, with no natural density conclusion for populations with jumps.

[滑动窗的精确分布](WindowOrder.md)给出所有无理窗长、固定总质量下最集中的窗函数。它由两个嵌套区间决定，从而能求出完整的极限最优值曲线。在有极限下降的互素轨道中，按参数上限统计，下降量占峰顶增益的比例的中位数趋于 $0.54373$。这里的增益相对参考格计算。

[格子附近的增距运动](GridMotion.md)证明每条固定互素轨道上，放大间距 $1-\varepsilon$ 满足 $C/N^2\le\varepsilon\le c/N$ 时，所有可行构型都能作严格增距运动。[正常层级](RegularLevels.md)将其与滑动窗等号情形合并，排除有限方形中一整段间距的真跳跃。按参数界统计，约 $47.37\%$ 的互素轨道由此保证从 $(1-c/N)/\ell$ 到 $1/\ell$ 的内部间距均无跳。这里 $N=2Mk$，$c>0$ 可依赖轨道。尚未排除该点数在更小间距处发生跳跃。

[Window order](WindowOrder.md) gives a sharp concentration theorem at arbitrary irrational window lengths, and the full signed limiting profile. [Grid motion](GridMotion.md) and [regular levels](RegularLevels.md) exclude actual jumps throughout $(0,T_n)\cap[(1-c/N)/\ell,1/\ell]$ for a class of primitive orbits of limiting proportion $1-\log 2/\log(2+\sqrt3)$ by norm. These exclusions are restricted to spacings close to the grid.

[多条相位轨道的方差](CycleWindows.md)和[任意固定公因数的方格](CycleGrids.md)取消了互素假设。[数列分布](CycleCounts.md)给出完整分类。按 $0<3k^2-M^2\le Y$ 计数，每条数列只计一次。当 $Y$ 趋于无穷时，有极限下降的比例趋于 $\log2/\log(2+\sqrt3)$。另有约 $47.37\%$ 的数列可保证在原格间距下方的指定区间内没有有限点数的真跳跃。前一类的极限下降可以位于原格间距上方，因此这两个统计对象可能重叠。所选数列的点数有 $5/8$ 为偶数，这里先在固定范数界下令点数上限趋于无穷，再令范数界趋于无穷。

[Coupled circles](CycleWindows.md), [the square reduction](CycleGrids.md) and [the arithmetic count](CycleCounts.md) extend the limit classification and regular-interval exclusions to every fixed common divisor. They include an area inequality for two monotone functions, a parity correction at the first step and the exact residue laws for integer populations sampled from the orbits. Those laws do not give the density of integers with a true jump. Replay [cycle_counts.py](../../scripts/peak_paths/cycle_counts.py) for the exceptional cases and regression checks.

[角点的影响](CornerScale.md)求出了每个极限下降层级在 $k^{-6}$ 间距尺度上的真实最优值得分极限。按参数界统计有极限下降的数列，迫使零个、一个、两个原子留在物理角点的比例分别趋于 $1/4,1/2,1/4$。在这一级尺度，离角的代价由两个独立样本之间的平均距离决定。[角点排除定理](CornerExclusions.md)分类了在指定间距由低分支胜出的全部层级，并在每个这样的层级上排除覆盖指定间距的一整段有限网格真跳跃。到参数 $Y$ 为止，这类层级有 $3\log Y/(2\log(2+\sqrt3))+O(1)$ 个。对其他层级，严格增距的高分支仍需单独分析。

[The corner scale](CornerScale.md) determines the optimum on the $k^{-6}$ spacing scale around every limiting drop. The number of forced corner sites has limiting probabilities $1/4,1/2,1/4$ for zero, one and two. [Corner exclusions](CornerExclusions.md) classifies the cases where the lower-mass competitor wins at the explicit reference and proves an actual interval of continuity there. The integer replays are [corner_constant.py](../../scripts/peak_paths/corner_constant.py) and [corner_test.py](../../scripts/peak_paths/corner_test.py).

[单角点定理](OneCorner.md)用一个二次方程确定了四条数列上充分大项的精确最大间距 $T_n$，包括参数 39 的全部充分大项。最密构型除一个可在角落小范围活动的点外全部确定。距离和在其中仅由该点也位于角点的构型达到最大，相差正方形对称和重编号的视作相同。紧靠 $T_n$ 的左侧有宽度 $c k^{-7}$ 的无跳区间。程序的有限例子只验证可行性，充分大的具体起点未知。

[One corner](OneCorner.md) gives the exact square packing radius by a quadratic equation on four infinite sequences, all sufficiently large terms. Up to symmetry the only freedom at maximum separation is a single site near a corner. It also excludes jumps in an interval of length $c k^{-7}$ just below the maximum. The [sample checks](../../scripts/peak_paths/one_corner.py) certify feasibility on the finite examples, without an effective cutoff for optimality.

[角点附近的接触压力](CornerPressure.md)证明六条数列上各有宽度为 $k^{-6}$ 量级的区间，真实得分连续下降超过 $.0026$，区间内没有真跳。压力平衡还要求邻近真跳点对应的主要位移集中到单一半径。参数 39 的这一结论与同一点数下四原子窗口内的多次真跳形成对照。

[Corner pressure](CornerPressure.md) proves a fixed positive loss carried entirely by continuous variation on six sequences in a window of width of order $k^{-6}$. A stressed packing must concentrate its main displacement at a single radius. The numerical bounds use [corner_constant.py](../../scripts/peak_paths/corner_constant.py) and [corner_arc.py](../../scripts/peak_paths/corner_arc.py).

记 $a$ 为论文 V 的显式四原子间距，$b$ 为高峰类实际最大间距。由[拆分构造](../square/SplitPeaks.md)、[有限网格定位](../square/PeakLocalization.md)和[高峰端点定理](Endpoint.md)，记
$K=3+4\sqrt3$，$Q=39K^2/(2\sqrt3)$，$D_0=(21\sqrt3-33)/2$，则
$$
 b-a\sim\frac{39QD_0}{192\sqrt3}\,k^{-7},\qquad
 F_n(a)-F_n(a+)=\Theta(k^{-1}).
$$
高峰类在 $b$ 处的间距最大者具有连续四团的极限轮廓，各团的物理位置趋于角点，得分低于 $S(X)$。事实上当 $(s-a)/(b-a)$ 高于 $2(2-\sqrt2)^2$ 一个固定正量且 $s\le b$ 时，全局最优者均属于低峰类。特别地 $F_n(b)\le S(X)+1.4$。[低峰类的严格增距定理](LowPeak.md)进一步给出 $F_n(b)=F_n(b+)$。其证明先求长度 $z$ 的滑动窗方差的精确上界，再把取等条件转成所有活跃边同时变长的速度。此类最优得分在 $[a,b]$ 上的总变化只有 $O(k^{-2})$。

[主证明](MovingPeak.md)在 $(a,b)$ 内取宽度为 $\Theta(k^{-8})$ 的开区间 $I_k$。令 $d(s)=F_n(s)-F_n(s+)$。存在常数 $D_*>0$ 使
$$
 \sum_{s\in I_k}d(s)\longrightarrow D_*,
 \qquad \max_{s\in I_k}d(s)=O(k^{-1}),
 \qquad \int_{I_k}-F'_n(s)\,ds=O((\log k)/k).
$$
[全窗口定理](WholePeak.md)进一步控制 $[a,b]$ 上的所有损失。设 $\Phi$ 为论文 V 的连续得分原函数，$c_*=39\sqrt3/128$，$R(\mu_4)=4.2933967\ldots$ 由低峰类方差极值给出。则
$$
\begin{aligned}
 \sum_{a\le s\le b} d(s)&\to -c_*\min\Phi\,(4K-R(\mu_4))>5.7,\\
 \max_{a\le s\le b}d(s)&=\Theta(k^{-1}),\qquad
 \int_a^b -F_n'(s)\,ds=O(k^{-1/3}\log k).
\end{aligned}
$$
取该文第 1 节的移动参数 $h$。在 $.46<h<.48$ 内，仅计跳幅严格大于 $100/k$ 的间距就有 $\Theta(k)$ 个。这些跳幅之和大于 $1/100$。其证明使用两段总长 $2-7z$ 的可选相位区间来限制可取得分的覆盖数。所有更小跳幅的个数尚无同阶上界。

[跳幅的离散取值](ScoreSteps.md)进一步处理 $.445<h<.48$。跳幅大于 $300/k$ 的真跳跃有 $\Theta(k)$ 个，合计超过 $.29$。跳幅不超过 $200/k$ 的全部跳跃与连续变化合计仅为 $O((\log k)/k)$。两段允许相位上的首次返回诱导旋转 $\sqrt3-1$，给出三种相邻候选得分差。单个跳跃可以跨过多级，文中对这些连续级差的和也给出总误差估计。

[一般相位问题的分类](PhaseFrontier.md)适用于任意固定互素初值。对每个初值，极限最优质量在正参数内部至多有一个不连续点。一个整数递推给出它是否出现及其所在位置。在另一族显式初值上，相应的等权原子数趋于无穷。这里的极限是先固定初值，再令 Pell 序号趋于无穷。极限的不连续点数量没有给出有限点数下真跳跃次数的上界。

[增长缺额下的精确点数](FullCount.md)使用[反射格上的转向估计](ThinLifts.md)。设单位分离的方形边长为 $L$，$d=1+(P(L)-n)_+\le L^{1-\epsilon}$，$M,k$ 是 $2L,2L/\sqrt3$ 的最近整数。充分大时有 $n\le n_0=\lceil(M+1)(k+1)/2\rceil$。取等则所有点都与同一奇偶类三角格逐点配对，最大物理误差为 $O_\epsilon(d/L)$。此结论覆盖所有可行构型。证明迭代地把已匹配的外围替换为理想格，最后在局部极限中消去剩下的缺陷。它给出研究端点附近全部竞争构型的标签，仍需另证接触网络可以增距或给出最优值比较。

[Exact population bound](FullCount.md) and [the displacement estimate](ThinLifts.md) give complete triangular labels for every packing at the full integer population, uniformly up to any fixed power deficit $d\le L^{1-\epsilon}$. The maximum error is $O_\epsilon(d/L)$ at unit separation.

[完整网格的最优位移](SquareLift.md)和[中央横带的功](CentralWork.md)把无跳区间向外扩展。令 $m=M/2,h_*=\sqrt3 k/2,L=1/t,n=\lceil(M+1)(k+1)/2\rceil$。任取常数 $0<c<C$，当 $c\le k(L-m)\le C,0\le k(L-h_*)\le C$ 时，所有充分大的网格上，每个全局最优构型都能一阶严格增距。得分的一阶极值将横带内的水平误差控制到常数排的量级，竖向力路径比较再排除反复弯折承担全部功的可能。

[The optimal displacement](SquareLift.md) and [work across the center line](CentralWork.md) exclude jumps for full arrays that fit with horizontal room between $c/k$ and $C/k$ and vertical room between zero and $C/k$, for any fixed $0<c<C$.

[增长缺额下的匹配与计数](LatticePhases.md)把论文 IV 的格点周期限制推广到随边长增长的缺额。对任意固定 $0<\beta<1/2$，在 $X<n\le 2X$ 中，能在某个可行间距 $s$ 满足 $P(1/s)-n\le n^\beta$ 的点数仅有 $X^{2\beta+o(1)}$ 个。这是可行性限制，全体点数的跳跃问题需要研究更大的缺额。

[缺陷圆盘和装箱临界边长](DefectCircles.md)进一步给出首项精确的[整数点数分布律](CapacityLaw.md)。记 $d_n=\mathcal P(1/T_n)-n$。对 $H\to\infty$、$H=o(\sqrt X)$，
$$
             \#\{X<n\le2X:d_n\le H\}\sim\tfrac32 (\log 2)H^2 .
$$
这些整数聚集在 $\Theta(H)$ 段长度 $O(H)$ 的区间中，段间至少相距常数倍 $X/H$。因而在缺额不超过 $H$ 的间距内有真跳的点数也受这一上界限制。固定整数缺额上限为 3 时，进入此范围的点数恰有 67 条数列，忽略有限个初始项。前述四条有真跳的数列均在其中。[装箱加法常数](PackingConstant.md)还证明 $\limsup_{L\to\infty}(N(L)-\mathcal P(L))=1-1/\sqrt3$，并把超过此值的幅度限制到 $1/L$ 阶。

[Growing disks around defects](DefectCircles.md) give a first-order packing threshold. The [integer distribution law](CapacityLaw.md) yields a sharp equivalent for the count in a sublinear capacity window, the limiting joint law, and a discrete spectrum for bounded deficits. The [sharp additive packing constant](PackingConstant.md) is $1-1/\sqrt3$ in the limit superior. The proofs restrict feasible spacings. They do not bound the number of true jumps outside the window.

## 每个大点数下的多个极短下降区间

[两轴有余量时的中央孔](OpenSquare.md)研究 $t=1/L$ 及 $a=\alpha n/L^2$ 在足够靠近一的任意固定内部紧区间内的情形。令 $A=k(L-M/2)/2,b=k(L-\alpha k)/2$。对任意固定 $C$，当 $0\le A,b\le C$ 时，充分大后没有真跳。若两者还都离零有固定距离，则正则处的 $-tF'_n(t)/n^2$ 一致趋近一个显式积分，比相应的宏观斜率绝对值小 $0.03$ 以上。每个充分大的点数都有任意给定常数条这样的无跳窗。证明使用平行分支的自由边拼接和中央截线计算，文中固定了所引版本。压缩区间仍可能有真跳。

[Pressure with a central hole](OpenSquare.md) gives a global jump exclusion when both scaled slacks are bounded and nonnegative, and an integral formula for regular pressures on the strictly positive side. It applies to every sufficiently large population in any fixed inner band sufficiently close to saturation. It does not cover the full range of spacings.

[带权边界项](WeightedSurface.md)使用连续最优势的正部，允许中央有占固定正面积的空洞。[外圈共振](OuterResonance.md)证明，对任意固定正整数 $r$，每个充分大的 $n$ 都有 $r$ 个互不相交的内部间距区间，各宽 $O_r(n^{-2})$，且每段最优值至少下降 $n$。也可取任意 $0<\epsilon<1/5$，使每个大点数有 $\gg_\epsilon n^{\epsilon/2}$ 段各宽 $O(n^{-3/2})$、下降量 $\gg n^{11/10}$。这些下降量包括连续变化。要在这些区间内推出真跳跃仍需进一步论证。

[反射路径与横排弯曲](ReflectedFans.md)进一步证明，存在绝对常数 $B,c,c_1,C>0$，令 $b_n=n^{1/4}/\log^B n$，对每个充分大的 $n$ 和每个整数 $1\le r\le c b_n$，有 $r$ 个互不相交的内部间距区间，每段宽度至多 $Cr^2/n^2$，每段最优值下降至少 $c_1 n b_n$。在证明中，斜线逐级分散并到达起点的镜像，跨越不完整横排时只保留两端投影差，最后在保留的横排上积分位移梯度的行列式。此处的下降仍可包含连续部分。

[转向路径](TurningPaths.md)将缺陷上限提高到任意次线性幂。对任意固定 $0<\epsilon<1$ 及 $1\le r\le c_\epsilon n^{(1-\epsilon)/2}$，可取 $r$ 个互不相交的区间，宽度仍为 $O_\epsilon(r^2/n^2)$，各段至少下降 $c'_\epsilon n^{(3-\epsilon)/2}$。证明使用三角格上两条转向路径的方向和等于原方向这一恒等式，按例外圆盘的半径之和控制路径的受阻程度。结论对每个充分大的整数点数成立。

[整排弯曲的带权变差估计](RowBending.md)进一步定位了这些区间的两端。令 $g=m-\sqrt3 k/2>0$，$\ell$ 为最小点距归一到 1 的边长。每段下降都可以限制在 $.6158\le(m-\ell)/g^2\le.69$ 内。下端用两阶段格点变形实现，上端对所有高分竞争者使用相邻两排的投影比较和带权变差估计。连续变化仍包含在下降量中。

[各高度的到达时刻](RowClocks.md)把极限压缩问题化成相邻三列高度单调的有限表。固定一个高度区间，一排既有台阶跨完整个区间，又有其他边在区间内发生变化，这样的排至多有 $m/2$ 排。结合[整数证书](../../scripts/weighted_flux/row_clocks.py)，高分竞争者必须满足 $2(m-\ell)/g^2<2077/1600=1.298125$。七排十二步的表则达到 $1+((6-\sqrt{11})/5)^2=1.2880201\ldots$ 的极限压缩量。因此上一段的急降范围可缩小到 $.64401\le(m-\ell)/g^2\le.6490625$。此处仍未排除连续下降。

[斜向路径与中央空洞](DiagonalChannels.md)处理另一侧的近共振。若 $M=2m$ 和 $k$ 均为偶数，$0<g=\sqrt3 k/2-m=O(1/m)$，空洞半径取在文中的指定区间，则得分距带权上界为 $O(n)$ 时所需的最小边长，其首项修正为 $\sqrt3 qg/(p+\sqrt3 q)$，其中 $3p^2-q^2=2$。显式构造与全局竞争者的路径下界相差 $O(m^{-2})$。对应的间距区间宽 $O(m^{-4})$。这里的边长以最小点距为一来度量，得分按单位正方形计算。

[避开空洞的长通道](ClearChannels.md)允许得分缺额增长。取 $g=\sqrt3 k/2-m>0$，在指定的空洞半径下，对任意 $0<\theta<\epsilon<1$，若 $g\le m^{-\epsilon},\,d\le m^{1-\epsilon},\,m\le\ell\le m+g$，则 $\ell\ge L_0-C(g+m^\theta(d/m)^2)^2$。在这一侧，对每个充分大的 $n$，可取 $r\le n^{(1-\epsilon)/2}$ 段互不相交的区间，宽度 $O(r^2/n^2)$，每段下降 $\gg n^{5/4-\eta/2}\sqrt r$，其中 $0<\eta<\epsilon/2$。这同样包括连续下降。

[Weighted surface term](WeightedSurface.md) and [outer strips](OuterResonance.md) treat every sufficiently large population. For each fixed $r$ there are $r$ disjoint intervals of width $O_r(n^{-2})$ with loss at least $n$ each. The decrease includes continuous variation. The [angular and wall certificate](WeightedCertificate.md) gives the three coefficient tables, the integer verifier and the proof of its coverage. [Reflected paths](ReflectedFans.md) strengthens the loss per interval to $\gg n^{5/4}/\log^B n$ and permits $r\le c n^{1/4}/\log^B n$ at widths $O(r^2 n^{-2})$. [Turning paths](TurningPaths.md) further raises the guaranteed loss to $\gg_\epsilon n^{(3-\epsilon)/2}$ for $r\le c_\epsilon n^{(1-\epsilon)/2}$ at the same width scale, for any fixed $0<\epsilon<1$. The path and determinant tests are in [fans.py](../../scripts/weighted_flux/fans.py). [Bending of complete rows](RowBending.md) locates these losses within $.6158\le(m-\ell)/g^2\le.69$ for the positive mismatch $g=m-\sqrt3 k/2$. The two-stage deformation and the weighted variation bound are checked in [bending.py](../../scripts/weighted_flux/bending.py). [Diagonal channels](DiagonalChannels.md) gives an explicit construction and a matching first order bound on the other side of the near coincidence. The integer tests of the steps and the reflected paths are in [channels.py](../../scripts/weighted_flux/channels.py). [Clear channels](ClearChannels.md) extends the second order error bound to growing deficits. For fixed $r$ the resulting $r$ losses, including continuous variation, are each at least $n^{5/4-o(1)}$ in intervals of width $O_r(n^{-2})$ below the corresponding $1/m$.

[空洞投影宽度](HoleWidth.md)求出了格子略高于正方形时，接近饱和的各个固定面积比例区间内的首项临界边长。设 $b=1-\sqrt3 n/(2m^2)$，$W(b)$ 是连续最优空洞在坐标 $x-y/\sqrt3$ 上的投影宽度。取首个满足 $p-q/\sqrt3<W(b)$ 的 $q\ge1$，其中 $p=\lceil q/\sqrt3\rceil$。在相邻纪录值之间，高分门槛为
$$
              m+\frac{\sqrt3 q}{p+\sqrt3 q}g-\Theta(g^2),
                      \qquad g=\sqrt3 k/2-m>0 .
$$
这里 $k$ 为偶数，高分指 $d\le C(1+mg)$，$C$ 充分大。构造把两条割线分别倾斜到空洞内。全局上界使用[外圈晶格坐标](ExteriorCoordinates.md)在避开例外圆盘的路径上控制角度和边长误差。极限系数有两族算术台阶，它们随面积比例而变。尚不能从这些台阶直接计数同一个 $n$ 下的真跳跃。

[Arrival times](RowClocks.md) reduces row compression to finite tables satisfying a three-column monotonicity rule. A parity count and an [integer certificate](../../scripts/weighted_flux/row_clocks.py) narrow the interval above to $.64401\le(m-\ell)/g^2\le.6490625$. A seven-row table gives the lower construction. The count also gives a shorter proof of the fourth-root loss beyond the first front.

[The width of the hole](HoleWidth.md) determines the entire sequence of first-order coefficients near saturation on the tall-grid side. The two arithmetic families satisfy $3p^2-q^2=2,3$. [Exterior coordinates](ExteriorCoordinates.md) give real lattice labels outside small disks and bound the sum of squared changes there by $O(d^2/m)$. The tilted cuts and the upper records are tested in [hole_width.py](../../scripts/weighted_flux/hole_width.py).

[交替割线](AlternatingCuts.md)求出其中一族门槛的精确二阶项。固定充分大的 $q+\sqrt3 p=(1+\sqrt3)(2+\sqrt3)^l$，在 $W(b)$ 从上方趋于 $p-q/\sqrt3$ 时，高分构型的最小边长为
$$
 m+\frac{\sqrt3 q}{p+\sqrt3 q}g
          -\frac{4pq}{(p+\sqrt3 q)^3}g^2+o(g^2).
$$
交替使用全步和零步使二阶缩短量加倍。上界先用镜面两边的平均确定极限位移，再用行列式控制斜带上的平方增量。对每个大点数，这一侧的多段下降可以进一步限制在宽度 $o(g^2/n)$ 内，见该文第 8 节的参数范围。这里的下降仍含连续损失。

[Alternating cuts](AlternatingCuts.md) doubles the quadratic gain at the even upper records and proves the sharp coefficient as the projected width tends to the record from above. The converse applies to all competitors in a growing deficit range. [The checks](../../scripts/weighted_flux/alternating.py) include the step counts over the double period.

[阈值处的最优得分](CutScore.md)在上述极限并且 $mg\to\infty$ 时给出闭约束与严格右迹的共同首项。两类最优构型在空洞外都有相同的极限位移，允许正方形对称。证明对空洞投影带内只剩一侧可比较的位移使用了力的方向和横排不等式。在显式交替构造的间距处，单次跳幅为 $o(nmg)$。这一上界没有覆盖再增距后的急降区间。

[The score at the threshold](CutScore.md) gives the common leading term for the optimal value and its strict right trace at the alternating construction. It determines the limiting displacement of both kinds of optimizers in the entire exterior up to symmetry, including the portions shadowed by the hole.

## 空洞大小与全局损失的幂次

[空洞传播轮数](HoleRounds.md)给出全局最优值和严格右迹的双边幂次估计。每个充分大的固定整数 $j$ 都对应一段面积比例，在每个充分大的 $n$ 上都能取到。令 $g=m-\sqrt3 k/2>0$，取 $C_0g^2\le\sigma\le m^{-\epsilon}$，则
$$
            F_n(1/m)-F_n(1/(m-\sigma))\asymp n m\,\sigma^{2^{-j}} .
$$
同样的估计适用于右端的严格右迹。这里 $j$ 是由连续空洞两个方向的宽度递推得到的轮数。证明用格线穿过先前可动点集来构造下一轮的移动，并对任意高分构型从外向内反推。区间的端点与点数一起改变。这个幂次不等于在固定点数下已经证明有相应阶数的连续下折。核验程序见 [hole_rounds.py](../../scripts/weighted_flux/hole_rounds.py)。

[Dyadic powers of the global loss](HoleRounds.md) proves a two-sided estimate on the decrease of the actual optimum for every sufficiently small exponent of the form $2^{-j}$. Any fixed finite list of these powers occurs at every sufficiently large population in different intervals. The powers describe changing scales as the population grows, with the same order for the strict trace. They allow jumps as well as continuous variation.

## 同一整数对内的多次急降

[同一次近共振中的多重尺度](OneResonance.md)将空洞传播与斜向通道合并。给定任意正整数 $L$，对每个充分大的 $n$，可在**同一组** $m,k$，$g=\sqrt3 k/2-m\asymp n^{-1/2}$ 下取出 $L$ 段互不相交的间距区间。每段宽 $\asymp n^{-2}$，相邻段相距 $\asymp n^{-3/2}$，每段内必有真跳跃或连续下折。还可以使每段中全局最优得分相对带权上界的前后缺额之比趋于无穷。证明分别处理连续两轮选中同一有理斜率的情形和斜率改变的情形。

另有同一批点的连续增距构造，得分递减，分段严格凸，并在所有首项门槛处发生右导数为负无穷的连续下折。它给出的得分缺额在指定的二阶区间外与全局结果同阶，某些二阶区间内则有得分显著更高的交替割线构型。这些局部比较还未确定真跳跃的个数。整数检验见 [one_resonance.cpp](../../scripts/weighted_flux/one_resonance.cpp)。

[Many losses at a single near coincidence](OneResonance.md) gives any fixed number of distinct rapid decreases in one group, for every sufficiently large population. Each contains a jump or a downward turn. The deficit is determined up to constant factors except in specific second-order intervals where two successive rounds select the same rational slope. One continuous path of packings realizes all the uncorrected scales. At repeated slopes a different construction improves its deficit by a factor tending to infinity.

[交替割线的连续变形](FoldedCuts.md)证明，空洞投影相对偶数号纪录值有固定正余量时，可以在保留原有点的条件下继续增距。变形使二阶缩短系数从 $4pq/(p+\sqrt3 q)^3$ 提高到它的一个严格大于一的固定倍数，改进量随余量缩小而退化。该结果也适用于连续两轮选中同一斜率的情形。文末给出三组网格的整数检验程序。

[Opening the alternating cuts](FoldedCuts.md) gives a continuous deformation which strictly improves the second-order coefficient at fixed positive width surplus. It applies also at the repeated slopes of the preceding result.

## 整排弯曲与最优得分

取 $g=m-\sqrt3 k/2>0$，设 $mg\to\infty$、$g\le m^{-\epsilon}$，面积参数 $\sqrt3 n/(2\ell^2)$ 从下方趋于 1。记 $E=2(m-\ell)/g^2$。对 $0\le E\le1$，[单前沿的得分定理](BendingScore.md)给出
$$
       \frac{\sqrt3}{2nmg}\big(F_n(1/m)-F_n(1/\ell)\big)
                           = C_1\sqrt E + o(1).
$$
[第二次弯曲](SecondBend.md)证明，对固定的充分小 $\delta>0$，从 $E=1$ 到 $E=1+\delta$ 的归一化损失在取上下极限后同为 $\delta^{1/4}$ 阶。单前沿构造本身还可以保持全部点标签连续增距。这一有限构型事实与全局最优值的极限估计分别证明。每个充分大的 $n$ 都有多段这样的区间。两项结果均未确定这些区间内的真跳跃次数。

[The cost of bending](BendingScore.md) identifies the optimal score and limiting front for $0\le E\le1$. [The second bend](SecondBend.md) gives the fourth-root order of the additional loss just past this profile, and an exact continuation of the grid at full height. The limit is taken first in the population and then in the excess over $E=1$.

[有限构型的增距阶数](FrontDepth.md)与[严格局部最优性](FrontMaxima.md)把上述现象落实到每个充分大的点数。给定 $\lambda>0$，至少有 $c_\lambda\sqrt n$ 个不同内部间距 $t$，各有严格局部最优构型 $X$，满足 $0\le F_n(t)-S(X)\le\lambda n^{3/2}$。在 $X$ 的一个固定邻域内，增距 $u$ 时的最优得分损失为 $b_X u^{1/4}+o_X(u^{1/4})$，其中 $b_X>0$。这些局部最优值尚不能计入全局下折数。通过中央空洞的路径下标可用 [front_depth.py](../../scripts/weighted_flux/front_depth.py) 复核。

[Opening at full height](FrontDepth.md) and [local maxima](FrontMaxima.md) give sharp local maxima of deletion depth two at $\gg_\lambda\sqrt n$ different spacings for every sufficiently large population, within $\lambda n^{3/2}$ of the global value for any fixed $\lambda>0$. At these maxima the local loss has exact leading power $1/4$. The global comparison on this finer scale remains open.

## 联合计数与支撑斜率

**Planar lattice rigidity · 平面晶格刚性**　[English PDF](phase-rigidity.pdf) · [中文 PDF](phase-rigidity-zh.pdf) · [Shared source · 共用源码](phase-rigidity-body.tex)

[三相位刚性](PhaseRigidity.md)将格点匹配中的 $d\log^A(2+\ell)$ 改进为 $d$，从而使上面的容量窗口计数达到 $\Theta(X^{2\beta})$（$0<\beta<1/2$）。证明利用倒格的三个方向在各个发散频率尺度上共同选取一个频率，再用频率中位数固定参考旋转。

结合[共振区间上的下折与跳跃](ResonantTurns.md)，[三相位刚性第 8 节](PhaseRigidity.md)证明，对每个充分大的整数 $n$，
$$
           J(n)+K(n)\gg \sqrt n .
$$
在靠近饱和的固定内带上，支撑斜率总宽度的分布律一致误差为 $\Theta(n^{-1/3})$。最小凹上界的接触点分成 $\Theta(n^{1/3})$ 组，每组直径为 $O(n^{-2/3})$。对任意固定 $0<\epsilon<1$ 和 $1\le r\le c_\epsilon n^{(1-\epsilon)/2}$，还有
$$
 J(n)+V(n)+\frac{r^2 L(n)}{c'_\epsilon n^{(7-\epsilon)/2}}\ge r .
$$
这一估计本身允许真跳跃和竖直下折的合计数沿子列有界。后续[论文 VII](../turns/paperVII-zh.pdf) 在固定中央孔的面积带上逐个定位连续平方根折点，证明 $V(n)\to\infty$，由此排除了该情形。[论证与核验](../turns/README.md)同时列出首段连续损失和真跳幅的范围。

[Three lattice phases](PhaseRigidity.md) gives a linear rigidity estimate, including values modulo the lattice. With [resonant turns](ResonantTurns.md) it yields $J(n)+K(n)\gg\sqrt n$ for every sufficiently large integer, a uniform distribution error of exact order $n^{-1/3}$ for supporting slopes and $\Theta(n^{1/3})$ arithmetic groups of contacts. [Paper VII](../turns/paperVII.pdf) separately proves $V(n)\to\infty$, and hence $K(n)\to\infty$, through all integers. The all-population divergence of the genuine jump count $J(n)$ remains open.

## 空洞边缘的接触力

在固定小空洞、得分缺额 $d=O(1)$ 的条件下，[自由边缘替换](FreeEdge.md)和[边缘应力](BoundaryStress.md)证明，对全局最优或严格右迹最优构型，归一化的非负接触应力在极限中不给空洞边界任何质量。证明在边界处放大点集，通过互相抵消点数变化得到共同的每点价格。定向边权给出边缘直链的严格损失，沿可变高度拼接的晶格将其排除。[竖直压力比例](StressRatio.md)证明，对自应力或趋于无穷的归一化压力，在 $D_i<W(b)<D_{i-1}$ 内，竖直份额至多为 $\sqrt3 q_i/(p_i+\sqrt3 q_i)+o(1)$。这个上限对极限平衡方程是尖锐的。实际最优者能否持续产生这样的应力仍待判定。

For optimal packings at bounded deficit and fixed small hole fraction, [a local replacement](FreeEdge.md) and [stress compactness](BoundaryStress.md) exclude concentration of contact stress on the free boundary. A [sharp bound on the vertical fraction](StressRatio.md) of the limiting stress uses the same rational records as the high-score threshold. It also applies to the regular points carrying rapid continuous loss. The constant checks in [free_edge.py](../../scripts/weighted_flux/free_edge.py) supplement the angular certificate.

[两条格线上的匹配](TwoLines.md)与[边缘形变的一阶矩](EdgeDecay.md)将上述控制推广到 $d\le\ell^{\epsilon_*}$，其中 $\epsilon_*>0$。[刚核中央面](GrowingStress.md)进一步证明，在此范围内，任意刚核的中央面在极限中包含连续空洞沿三条格线方向的外接六边形。面内有正比例的非核点。对每个充分大的点数，可在多项式多个互不相交的间距区间上同时检验真跳和连续高压这两种可能性。

[Pointwise lattice matching](TwoLines.md) and [the edge moment bound](EdgeDecay.md) extend the force test to growing deficits. The [central face theorem](GrowingStress.md) shows that any rigid core leaves a positive fraction of noncore sites inside its central face. The estimates apply in polynomially many intervals for each sufficiently large population.

[完整横带中的压力功](BandWork.md)在 $g=m-\alpha k\asymp1/m$、$d=O(1)$ 时给出墙边和内区的逐点匹配，远离闭空洞的每个紧区只需排除有限个极限位置。在完整的横带中，沿竖向接触力路径传递的归一化竖直位移，其首尾之差的绝对值按流量积分趋于零。这排除了单排大幅反复弯折承担一阶压力功的机制，仍需控制二阶项、异常位置和穿过空洞高度的横排。

[Pressure on complete bands](BandWork.md) gives a uniform match up to flat walls away from a locally finite exceptional set in the exterior. Inside a complete horizontal band the vertical contact paths transport the scaled vertical displacement with vanishing integrated change. This rules out first-order work from repeated large bends concentrated on one row. The estimate allows second-order work and does not cover paths through the exceptional set or the hole region.

## 局部缺陷与全局最优性

[双空位替换](TwoVacancies.md)证明，在受力非零且势有固定余量的内区，若点集以 $m^{-c}$ 精度匹配到允许缺位的三角格，两个空位的距离至少为常数倍的 $\log m$，这里要求周围有文中规定的匹配范围。证明从一对相邻空位出发，逐轮将可严格增距的三角区域边长加倍。若全局最优构型或右迹最优构型在这样的内点附近局部收敛到三角格的有限重排，即使重排含离格点，净缺额也至多为一。

[指数尾部](ExponentialTails.md)证明，三角格在有限异常区外的平方可和位移，若保持每一条原单位边长度至少为一，则半径 $R$ 外的位移平方和至多是 $C e^{-cR}$。双空位构造表明指数中半径的一次幂是最优的。两个结论的指数常数尚不能直接对接。

[Two vacancies](TwoVacancies.md) gives a strict local replacement in a triangular patch and implications for global and right-trace optimizers. [Exponential tails](ExponentialTails.md) proves a sharp decay order for square-summable lattice displacements outside a finite defective region.

## 论证结构与核验范围

1. [整体匹配](../square/SurfaceMatching.md)、[两峰定理](../square/TwoPeaks.md)、[相位间隔](../square/PeakSeparation.md)、[定位](../square/PeakLocalization.md)及[得分原函数](../square/InfiniteJumps.md)适用于任意全局竞争者。对得分足够高且严格超过 $a$ 的间距，四个质量团离墙有固定物理距离。可以用一对相差 $T$ 的参考编号及其反射来表示，实际质量只要求一阶矩有界。
2. 在每团内部取正质量累积分布。三个相邻短窗的二次项合并为 $-2A^2 f(u,v)$，其中 $f(u,v)=u^2+v^2-uv-v$。真正起作用的是允许共轭长窗取高值的例外位置。见[四窗不等式](PathBound.md) §§1–5。有限分区覆盖连续的两个相位与两个单调序列，允许退化端点和合并的相邻编号。
3. [四窗不等式 §§6–7](PathBound.md)给出亏损控制、两种近取等轮廓和两个核函数同时为正的区间。[主证明 §§3–4](MovingPeak.md)先在两个切口接近的区域合并求和，再在固定半径上消去尾质量误差。缺失的墙边起点用 $j=M+dk,\ Tj\equiv j-2M$ 的普通横边控制。保留斜边非负余量进一步消去对数因子。如果仅用到 §4.4，则同一论证已给出 $J(n)\gg k/\log k$。
4. [主证明 §5](MovingPeak.md)给出实际可行的两格拆分。它逐一检查长短窗切开修正项时的端点。与上界配合后，得分在移动窗口中一致逼近一个离散序列的前缀最大值，误差为 $O(1/k)$。该序列相邻项之差也为 $O(1/k)$。极限是沿无理斜率直线取连续原函数的前缀极值，存在总上升量严格为正的固定区间。
5. [主证明 §6](MovingPeak.md)另行估计最优值函数的值域长度。在可能的 $O(k)$ 个整数编号上，两种轮廓把可取得分限制在总长度 $O((\log k)/k)$ 的区间并内。这才排除了连续快速下降承担主要损失的可能。利用论文 II 的有限分段和左连续性，值域中遗漏的开区间对应真正向右跳降。

## Lean

[得分覆盖与点数递推](lean/README.md)使用仓库中正方形最优值、严格右迹、跳点和 Pell 点数的定义。取开区间内全体得分的 $N$ 个闭区间覆盖，总长度为 $L$。对任意 $\eta\ge0$，已形式化
$$
 F_n(a+)-F_n(b)\le L+N\eta+\sum_{a<t<b,\ d(t)>\eta}d(t).
$$
文件同时核验了从全窗口定理第 7 节的覆盖数据得到大跳幅计数、子序列增长和两个剩余类无界的推论。产生覆盖的几何估计仍由解析证明给出。

The [Lean supplement](lean/README.md) proves the score cover inequality for the actual right trace and the quantitative implications of the geometric input. Run it with the repository's Lean environment.

~~~sh
bash papers/paths/lean/check.sh
~~~

## Reproduction · 复核

From the repository root with Python 3.10 or newer, run

~~~sh
python3 scripts/peak_paths/check.py
python3 scripts/peak_paths/audit.py
python3 scripts/peak_paths/moving.py
python3 scripts/peak_paths/returns.py
python3 scripts/peak_paths/even_returns.py
python3 scripts/peak_paths/two_limits.py
python3 scripts/peak_paths/two_site.py
python3 scripts/peak_paths/extra_rows.py
python3 scripts/check_split_peaks.py
python3 scripts/peak_paths/wall.py
python3 scripts/peak_paths/chain.py
python3 scripts/peak_paths/corner_windows.py
python3 scripts/peak_paths/frontier.py
python3 scripts/peak_paths/populations.py
python3 scripts/peak_paths/two_atoms.py
python3 scripts/peak_paths/levels.py
python3 scripts/peak_paths/four_orbits.py
python3 scripts/peak_paths/window_order.py
python3 scripts/peak_paths/regular_levels.py
python3 scripts/peak_paths/cycle_counts.py
python3 scripts/peak_paths/capacity_law.py
python3 scripts/check_vacancy_score.py
~~~

* [check.py](../../scripts/peak_paths/check.py) verifies [the saved integer weights](../../scripts/peak_paths/paths.json.gz), including the phase subdivision, every branch, the corner checks, and the 48 auxiliary interval tests. It imports [geometry.py](../../scripts/peak_paths/geometry.py) and [anchor.py](../../scripts/peak_paths/anchor.py). The checker uses the standard library. There are 1,890 phase vertices, 9,941 strict leaves, and 60 corner leaves.
* [audit.py](../../scripts/peak_paths/audit.py) repeats the line intersections and labelled columns by a second implementation at two rational bounds for $z$. Both agree on all 19,601 pooled columns. [moving.py](../../scripts/peak_paths/moving.py) checks the short and long window indices at 28 placements on seven Pell grids, accounting for every constant block. These additional checks test the arithmetic in the proof. The uniform construction in §5 is analytic.
* [returns.py](../../scripts/peak_paths/returns.py) checks the four return intervals and the monotone quadratures of [ScoreSteps](ScoreSteps.md).
* [check_split_peaks.py](../../scripts/check_split_peaks.py) is a separate rank check for the longer construction used for the first jump. It is unnecessary for the count in the smaller window.
* [Endpoint](Endpoint.md) uses four additional checks. They treat horizontal starts crossing a wall, reflected groups, three or four successive sites, and the exact corner construction. Its last comparison uses the integer bounds on the score primitive. This endpoint result is independent of the count in the moving window.
* [LowPeak](LowPeak.md) treats the low score by a window variance inequality and an improving velocity. [WholePeak](WholePeak.md) extends the moving comparison to horizontal walls and uses the same integer bounds on the score primitive in §7.
* [levels.py](../../scripts/peak_paths/levels.py) enumerates the signed phase exceptions and checks the arithmetic classification against [PhaseFrontier](PhaseFrontier.md).
* [window_order.py](../../scripts/peak_paths/window_order.py) checks the concentration formula on finite supports and certifies the table of seven right limits. [regular_levels.py](../../scripts/peak_paths/regular_levels.py) verifies the arithmetic exception test and checks the velocity correction identities.
* [three_chain.py](../../scripts/peak_paths/three_chain.py) checks the endpoint arithmetic of [NineOrbits](NineOrbits.md) and every short and long label for 296,208 starts over twelve sample placements.
* [nine_loads.cpp](../../scripts/peak_paths/nine_loads.cpp) certifies the chain inequality of [NineLoads](NineLoads.md) on a tree of 80,175 nodes. [nine_sites.py](../../scripts/peak_paths/nine_sites.py) checks the population arithmetic and 3,776 cut intervals from [NineBuild](NineBuild.md).
* [five_check.py](../../scripts/peak_paths/five_check.py) checks the [five-circle inequality](FiveTests.md) with integer arithmetic at 3,356 labeled vertices. [five_sites.py](../../scripts/peak_paths/five_sites.py) checks the distribution constants and 3,696 sample cut pieces in the matching construction.
* [six_sites.py](../../scripts/peak_paths/six_sites.py) checks the growth constants, progression formulas and all three-layer cuts in the sample placements for [SixGrid](SixGrid.md).
* [four_orbits.py](../../scripts/peak_paths/four_orbits.py) checks the six affine cells and progression formulas of [FourOrbits](FourOrbits.md).
* [two_atoms.py](../../scripts/peak_paths/two_atoms.py) verifies the jump and population ratio bounds, the initial table and the sparse window checks of [TwoAtoms](TwoAtoms.md).
* [populations.py](../../scripts/peak_paths/populations.py) checks 42 placements on seven odd-$k$ grids and the sample progression counts of [Populations](Populations.md).
* [frontier.py](../../scripts/peak_paths/frontier.py) enumerates the three arithmetic exceptions in [PhaseFrontier §4](PhaseFrontier.md) and checks sample recurrences and population residues using only integer arithmetic.
* The optional [generator](../../scripts/peak_paths/generate.py) uses SciPy to search for weights. To generate a fresh certificate in a separate directory, copy the Python files there before running it. Its floating point proposals have no role in the acceptance criteria.

To replay the local inequalities used for the sharp weighted surface estimate, use a C++17 compiler with signed 128-bit integer support. This separate calculation is only needed for the results on the exterior of the central hole.

~~~sh
cd scripts/weighted_flux
g++ -std=c++17 -O3 check.cpp -o /tmp/weighted-check
/tmp/weighted-check wall.txt diag.txt mixed.txt
python3 channels.py
python3 hole_width.py
python3 alternating.py
python3 hole_rounds.py
python3 clear_channels.py
python3 fans.py
python3 bending.py
python3 row_clocks.py
python3 second_bend.py
python3 front_depth.py
python3 vacancies.py
python3 free_edge.py
~~~

作者马润轩提出研究问题和方向。作者使用 OpenAI Codex（GPT-6）探索数学方法、推导证明、编写程序和整理文稿。作者对稿件内容负责。作者声明无相关经济或非经济利益冲突。

Runxuan Ma posed the problem and set the research direction. The author used OpenAI Codex (GPT-6) for mathematical exploration, proof derivation, programming, and drafting. The author is responsible for the manuscript. The author declares no relevant financial or non-financial competing interests.

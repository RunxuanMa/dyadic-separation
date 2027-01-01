# 有限核验

[opening_rates.py](opening_rates.py) 对 [WallCalibration (4)–(7)](../proofs/WallCalibration.md) 用整数坐标核验两种相位，含全部短、长首末排组合及角点。1352 个矩形共 356928 个点，62868 个有墙标记，274456 次内点仿射压力与二阶矩检验。另以 1000 组有理数据核验 [AnnularPairs (8)](../proofs/AnnularPairs.md) 的重心插值消转动。运行 python3 -B papers/bulk-jumps/certificates/opening_rates.py。这些检查不代替连续估计及开窗量词的证明。


[probe_flow.py](probe_flow.py) 枚举 [ProbeFlow (1)](../proofs/ProbeFlow.md) 中 12032 种整体平移，含 41 次有序点对恰好相切的检验。另用 1000 组有理坐标与速度核对 [ProbeWork (2)](../proofs/ProbeWork.md) 的等式、各墙端符号及截断上界。运行 python3 -B papers/bulk-jumps/certificates/probe_flow.py。后半是代数检验，不要求速度来自实际最优曲线。


[marked_trace.py](marked_trace.py) 检验 [MarkedTrace](../proofs/MarkedTrace.md) 的可选步比较及 [TwoSidedNorm](../proofs/TwoSidedNorm.md) 的得分换算。1000 个整数格例上共检验 48635 个端点，其中 10793 个需用负向修正。另检验 162 组有理参数的恒等式。用 python3 -B papers/bulk-jumps/certificates/marked_trace.py 可复现。此程序没有假设整数格例为真实全局最优者。


[wall_remainder.py](wall_remainder.py) 检查 [WallRemainder](../proofs/WallRemainder.md) 的分段费用及空弦检验和 [TipEntry (4)](../proofs/TipEntry.md) 的两种斜向记录。1000 条有理单位步路径中有 542 条离开扩大带、974 条用于截面检验。四种格步的全部 65536 个八步词中，16960 个用首次下降，39009 个在两斜步锥内按两段比较，9567 个要改用反射的编号。运行 `python3 -B papers/bulk-jumps/certificates/wall_remainder.py`。只检查费用和标号，路径不必能在一个真实最优者中实现。


第 26–30 项在 papers/bulk-jumps 运行 python3 -B certificates/slit_times.py、python3 -B certificates/mean_flow.py、python3 -B certificates/zigzag.py 和 python3 -B certificates/front_replay.py。后两项分别检查真实格点压力平衡和替换、后缀最大值与快表及合并高段在两种奇偶两种方向的组合。初选不补排的样例中两阶段扣宽不足，按缺额各加一个高段后通过。数值检查不替代得分证明。

第 25 项在 papers/bulk-jumps 运行 python3 -B certificates/mean_flow.py。用有理分段三次函数检验带跃变数据的分部积分、平均后投影和换排项，包括未经纠正的功确为负的情形。另查两层三角格单点下沉的反例与 HalfReaction 的幂次。


第 21–24 项从 papers/bulk-jumps 运行 OPENBLAS_NUM_THREADS=1 python3 -B certificates/accordion.py 以及 python3 -B certificates/ 下的 graded_sections.py、slope_projection.py、smooth_projection.py。依次检查三脚小折和同间距替换、侧口水平力配对、真实横坐标上的逐次投影、端部反射与换排的恒等式及各门槛的有理幂次。有限测试不承担全局定位或渐近几何证明。


在仓库根目录运行 `python3 papers/bulk-jumps/certificates/table.py`。只需 Python 标准库。程序逐格验证高度范围、相邻排锥序、每排平方能量和宽高比，用整数或有理数计算。它检验的是 [TableThreshold 命题 2](../proofs/TableThreshold.md) 的严格下界。

运行 `python3 papers/bulk-jumps/certificates/thin_core.py` 可用有理数重放 [NarrowStress](../proofs/NarrowStress.md) 和 [ThinCore](../proofs/ThinCore.md) 的指数端点，检查两斜向合成及深度计费，并在有理单位步中核对 3044 个可取整的路径端点区间。程序不检验自由边局部极限和全部构型的受力性质。

运行 `python3 papers/bulk-jumps/certificates/oblique_work.py` 可复核 [ClippedPorts](../proofs/ClippedPorts.md) 的两次分部求和及 [OffsetCuts](../proofs/OffsetCuts.md)、[ObliqueWork](../proofs/ObliqueWork.md) 的幂次。50625 组抽象排流中有 68 组即使两侧各排流量相等，截断也使负总功变成正值。另有 990 个有理单位接触区间检验边界功方向。这些小算例不检验全局最优性。

运行 `python3 papers/bulk-jumps/certificates/forced_flow.py` 检查 [OpenRows](../proofs/OpenRows.md) 的转向路径和端口符号、[FlatCuts](../proofs/FlatCuts.md) 的指数多边形顶点及 [ForcedFlow](../proofs/ForcedFlow.md) 的求和。501500 组步数对、36864 组排流组合（含 8676 组正增量）通过，关键二阶费用相对目标的最大指数为 $-13/400$。这些有限检查不替代无穷尺度的证明。

运行 `python3 papers/bulk-jumps/certificates/vertical_relay.py` 检验 [FlowTightness](../proofs/FlowTightness.md) 在竖墙截断后的二值投影包络，左右各 5751 组、整块 175808 组，另用有理数核对 [WallExcursion](../proofs/WallExcursion.md) 及 [VerticalRelay](../proofs/VerticalRelay.md) 的数值余量和不截大步时的反例列表。数组并不要求能实现为受力点集。

运行 `python3 papers/bulk-jumps/certificates/corner_ranks.py` 检查 [TangentApproach](../proofs/TangentApproach.md) 和 [CornerRanks](../proofs/CornerRanks.md) 的整数路径步骤。遍历 87381 个方向词，291527 个从指定底排离开后的首次编号增加，以及 102000 个离开梯形的边例，含 26864 个跨编号的边例。

运行 `python3 papers/bulk-jumps/certificates/rank_variation.py` 检验 [RankVariation](../proofs/RankVariation.md) 的换列端项、共同水平值截线、[CompactPorts](../proofs/CompactPorts.md) 的双向截断。共检查 11664 对小数组、78125 条高度序列中的 131250 个指定下降区间和 162000 组截口不等式。只核查有限步骤。

运行 `python3 papers/bulk-jumps/certificates/pair_relay.py` 检验 [PairRelay](../proofs/PairRelay.md) 的端排常数、计价余量、99132 张分母 36 的非空单调段列表及 1521 对平方和。含任意长度列表的证明见正文。

运行 `python3 papers/bulk-jumps/certificates/run_clocks.py`（需要 g++ 和 C++17）。以 [RunClocks](../proofs/RunClocks.md) 的新价格在临时目录重用 clocks.cpp 的单排检验，覆盖 79707 条线段与 13989785 个内截点。另用整数下舍入检查 751436 个单调段参数盒，用有理数检查 [RowRelay](../proofs/RowRelay.md) 的两组截断余量。

运行 `python3 papers/bulk-jumps/certificates/score_scales.py` 检查 [水平分流](../proofs/HorizontalRemoval.md) 的符号、截断、脱墙费用和一条等长斜步的投影反例。遍历 1458 组有理平衡数据及 6561 个非负逆斜率序列，包含得分空档。未把五点拱当作全局最优。

[Valley.lean](../lean/Valley.lean) 是同一构造的有限整数核验。[Slit.lean](../lean/Slit.lean) 给出单边估计、同一截口的合计不等式和递推。在独立的 Lean 4.24.0 测试环境中，这两个文件已分别通过检查。它们不包含几何前提的推导、极限交换或全局最优值的完整论证。当前未改变仓库顶层构建目标。


在仓库根目录运行 `python3 papers/bulk-jumps/certificates/opening.py`，可用精确有理数检查 [UniformOpening (11)](../proofs/UniformOpening.md) 的数值余量。程序对所选链直接保留系数 $1/a$ 配方，使用一套偏保守的 $D$ 和振幅间隔。程序给出的 $\tau$ 与误差上限仅用于检查最终的标量不等式，缺少从 $m$ 到这些条件的有效阈值。另穷举两种奇偶性下的四排小算例共 8192 组，检查绕禁边后截线对向上斜步的单调性。几何紧性、平衡估计和全局构造仍需解析证明。

## 排高表新界

从仓库根目录执行下列命令。

```bash
python3 papers/bulk-jumps/certificates/recursion.py
g++ -O2 -std=c++17 -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all papers/bulk-jumps/certificates/clocks.cpp -o /tmp/bulk-clocks
/tmp/bulk-clocks
```

第一项以有理数检查 [TableRecursion](../proofs/TableRecursion.md) 下界的递推不等式，并逐元生成两代实例。第二项不调用线性规划器，检查整数价格、滑动最小值、90824 条线段与 18517630 个内部能量截面。该文第 3 节证明为何这组检查足够覆盖任意多实数高度差。C++ 程序使用 GCC 或 Clang 的 128 位整数扩展。

另可运行 `python3 papers/bulk-jumps/certificates/fold.py`。这是递推出现前的一个较小独立见证，宽 168、高 97，最低排能量严格超过 1.28886333878234。它的最后五排在宽 16 的小谷中先做两次高度折叠再插入一个满高峰。

## 双表容量与九个窗口

从仓库根目录运行以下程序，使用 Python 标准库。

    python3 papers/bulk-jumps/certificates/slit_capacity.py
    python3 papers/bulk-jumps/certificates/nine_bands.py

第一项核对 [SlitCapacity](../proofs/SlitCapacity.md) 的离散价格、有限表及中带路径，第二项核对 [NineBands](../proofs/NineBands.md) 的有理数比较和有限见证。最左窗口还使用上一节的递推与价格证书。数值核对不单独证明有限点数的真跳。

## 负错配的一点空位

从仓库根目录运行

```bash
python3 papers/bulk-jumps/certificates/signed.py
python3 papers/bulk-jumps/certificates/signed_grid.py
```

第一项用有理数对表示 $\mathbb Q(\sqrt3)$，核对 [SignedVacancy](../proofs/SignedVacancy.md) 三个相位见证的水平余量、方差、分离参数及得分比较最后的常数。单层还用区间交长度复算方差，两层分别检查两种顺序。$\Phi$ 的界来自正文引用的既有证明。

第二项独立生成三张实际网，各删一个点。取指数 $j=4$，对 $D=23,26,44$ 分别留下 27989、104747、217183 点。坐标取有理数，边长改为 $Mk$，用整数逐条检查 83294、312941、649677 对短边及所有点的墙约束、位移界，再用位移界处理非近邻。得到实际归一参数分别大于 $.50,1,7.40$。本项取最接近目标相位的正权格步，未优化正原子的物理位置，验证的是实际可行性。没有在这三个样本网格上声称最优性或得分下界。

## 参数 11 和方心得分权

在仓库根目录运行下列两个标准库程序。

```bash
python3 papers/bulk-jumps/certificates/center.py
python3 papers/bulk-jumps/certificates/eleven.py
```

[center.py](center.py) 核验[方心权差](../proofs/CenterWeight.md)的下界 0.00014，保留区间的两指标上限为 120 和 16000，分别计算近区积分、长条误差及全尾界。[eleven.py](eleven.py) 使用 [signed.py](signed.py) 的二次域运算核验[单缺口比较](../proofs/Eleven.md)的十原子位置与右开方向，穷举 38 个有序带符号偏移，核对远处标号的费用余量。两个程序都未对全平面单缺口作枚举或验证。

[signed_grid.py](signed_grid.py) 也用整坐标验证了参数 11 的一组有理扰动。在第 4 项的 54466 个点上检查了 162460 个局部点对，得到缩放间距参数严格大于 $-3.42$。该样本只核验分离度。

## 参数 11 的右开线段

```bash
python3 papers/bulk-jumps/certificates/opening_ball.py
python3 papers/bulk-jumps/certificates/opening_segment.py
```

前者精确核对 [OpeningBall](../proofs/OpeningBall.md) 的参数窗口和严格余量。后者生成两套候选坐标，取整后用整数检验所有潜在取等边在整个线性插值过程中的距离下界。线段上的参数下界为 $-3.42+.17u$，这组点未作得分最优化。

## 参数 23 的四峰传递

```bash
python3 papers/bulk-jumps/certificates/center_ceiling.py
python3 papers/bulk-jumps/certificates/fifteen.py
python3 papers/bulk-jumps/certificates/copied_phase.py
```

第一项用整数求积、尾界和插值误差给出方心权差上界 0.013。第二项验证十五个窗的四种平移反射互不重叠，并核对严格者下界所需的扰动导数大于 0.016。第三项以二次域运算把四段连续相位分成 77 段，验证每段上两个可用横移的加权改进都大于 0.0417，同时核对 [FourTransfer](../proofs/FourTransfer.md) 的常数。证明中对所有严格者的分析及全平面归约独立于这三项有限核验。

## 全平面缺口的两个排除半径

```bash
python3 papers/bulk-jumps/certificates/ring_sectors.py
```

[VacancyRing 引理 2](../proofs/VacancyRing.md) 使用两组坐标验证相邻环点的不等式。两个半径分别为 0.314 和 0.375，后者附有射线边长限制。四组闭盒子二分检查用整数计算，分别检查 131601、158435、555033 和 653933 个盒子，最大深度分别为 43、43、42、42。原点邻域由解析估计解决。

## 角度加权后的排除半径

```bash
PYTHONDONTWRITEBYTECODE=1 python3 papers/bulk-jumps/certificates/angle_budget.py
```

[VacancyAngles](../proofs/VacancyAngles.md) 在没有射线长度限制时得到半径 0.375。证书分别检查环边两套坐标、长边旁的三个导数界和两类三角形的角差。全部区间用整数端点及整数平方根，每步保留公共边界。普通面检查了 500307 个盒子，两个可取等端点的小邻域由正文给出解析证明。

## 短边条件下覆盖最近格点六边形

```bash
PYTHONDONTWRITEBYTECODE=1 python3 papers/bulk-jumps/certificates/short_bonds.py
```

[ShortBonds](../proofs/ShortBonds.md) 用独立常数在两种环点坐标和三角形边长盒上核验，共检查 317433、166149 和 196415 个闭盒子。

## 最近格点相位

在仓库根目录运行 `python3 papers/bulk-jumps/certificates/generic_phase.py`。用整数检查 [GenericPhase](../proofs/GenericPhase.md) 引理 3 的六个方向上界。两种方向导数与三种长边数共检查 $547+241+70283+205+17$ 个闭盒，包括父盒。正三角形角落的导数下界、从局部变差到周长的积分与重号概率的计算在正文解析证明。

### 移动未用标号

在仓库根目录运行

```bash
g++ -std=c++17 -Wall -Wextra -Wconversion -Werror -pedantic -O3 \
  -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS \
  papers/bulk-jumps/certificates/move_hole.cpp -o /tmp/bulk-move-hole
/tmp/bulk-move-hole
python3 -B papers/bulk-jumps/certificates/move_faces.py
```

[MoveHole](../proofs/MoveHole.md) 第 6 节的面不等式沿用 angle_budget.py 的整数弦长界。Python 检查 4759485 个三边长盒，深度 65。第 7 节的 C++ 程序在投影平面上按三角形四分，以两个方向的最小和界处理可能靠近空位的点。普通相邻对共检查 10384 对，深度 6。特殊点检查 2025 个中心胞元，10042715 次相邻对计算，52198 条缓存记录。

### 六条径向射线与总超长

在仓库根目录运行

```bash
g++ -std=c++17 -Wall -Wextra -Wconversion -Werror -pedantic -O3 \
  -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS \
  papers/bulk-jumps/certificates/radial_ring.cpp -o /tmp/bulk-radial
/tmp/bulk-radial
python3 -B papers/bulk-jumps/certificates/radial_faces.py
```

[RadialBudget](../proofs/RadialBudget.md) 的扇形不等式检验了 2132257 对三角形胞元，用带符号 128 位整数处理四次修正项。面不等式程序以角差导数区间选样点，对六种附加项与符号的组合检查 4158 个闭盒。两种遍历均含父盒，最大深度分别为 20 和 36。

### 单峰返回与精确传递

在仓库根目录运行

```bash
python3 -B papers/bulk-jumps/certificates/one_site.py
git show 1a5131f:scripts/peak_paths/two_limits.py | python3 -B -
```

[ExactFour](../proofs/ExactFour.md) 引理 3 的证书在 $\mathbb Q(\sqrt3)$ 上检查两个位置的首次返回（各三段），对受限最小者的 81 个分段作 698 次仿射检验，再验证四个原有区间的加强下界。第二条命令重放主线提交 1a5131f 的第二次诱导、412 和 496 次仿射检验及四个平局的符号判定，需本地已有该提交。定理 5 的补点和推论 6 的取整是解析证明。

### 六点环的两条路径

在仓库根目录运行

```bash
g++ -std=c++17 -Wall -Wextra -Wconversion -Werror -pedantic -O3 \
  -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS \
  papers/bulk-jumps/certificates/two_arms.cpp -o /tmp/bulk-two-arms
/tmp/bulk-two-arms
python3 -B papers/bulk-jumps/certificates/radial_faces.py
```

[TwoArms](../proofs/TwoArms.md) 的四组不等式共检查 6215908 对闭三角形胞元，最大单端深度 10。面检验第二轮覆盖边长至 1.819，检查 4570 个闭盒，最大深度 36。两者均含父胞元。

### 无重号相位面积与单边超长

在仓库根目录运行

```bash
g++ -std=c++17 -Wall -Wextra -Wconversion -Werror -pedantic -O3 \
  -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS \
  papers/bulk-jumps/certificates/phase_gap.cpp -o /tmp/bulk-gap
/tmp/bulk-gap
```

[PhaseGap](../proofs/PhaseGap.md) 的局部角度估计检查 10268804 个长度和方向的闭盒，含父盒，最大深度 43。把程序顶部的尺度及两个常数 10000000、17320508、1547006 分别改为 20000000、34641016、3094011 再独立重分，四组分别为 812941、9436893、13317、123 个盒。单边结论中的相交对计数和概率估计是解析证明。

## 参数 47 的带负步四峰级

从仓库根目录运行 `python3 -B papers/bulk-jumps/certificates/signed_four.py`。复用 signed.py 的 $\mathbb Q(\sqrt3)$ 运算，检验 [SignedFour](../proofs/SignedFour.md) 中 22 个不同的窗切口、严格余量、324 个空位偏移、两组剩余相位和七步截断后的二次式。只依赖 Python 标准库。

## 参数 47 的严格定位及跳幅

```bash
python3 -B papers/bulk-jumps/certificates/signed_simplex.py
python3 -B papers/bulk-jumps/certificates/three_minima.py
python3 -B papers/bulk-jumps/certificates/full_47.py
```

第一项核对 [SignedSimplex](../proofs/SignedSimplex.md) 的仿射顺序和三种面，并在第 3 至 9 个实际有限格上复核 $T,Z$ 窗端点和空位两侧横步，有限例子只检查记号及取值。第二项验证 [ThreeMinima](../proofs/ThreeMinima.md) 的平移代价与常数。第三项验证 [Full47](../proofs/Full47.md) 的两轮仿射检验、77 与 89 步的返回公式和递推后参数范围。后续递推用主线 [two_limits.py](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/scripts/peak_paths/two_limits.py) 的第二个矩形和四个平局检验。全部程序仅用 Python 标准库。

## 单格平移

运行 `python3 -B papers/bulk-jumps/certificates/unit_shift.py`。对四个小网格逐点比较 [UnitShift](../proofs/UnitShift.md) 的方向差向量多重集和四个角点的主项，验证 [LostLeading](../proofs/LostLeading.md) 的常数余量，并对六个分母独立累加平移费用。任意分母的断点排除用正文的行列式证明。

## 更换空编号和长边

在仓库根目录可依次运行以下程序，均只用 Python 标准库。

```bash
python3 -B papers/bulk-jumps/certificates/free_ring.py
python3 -B papers/bulk-jumps/certificates/hinge_faces.py
python3 -B papers/bulk-jumps/certificates/one_line.py
python3 -B papers/bulk-jumps/certificates/patches.py
```

[FreeRing](../proofs/FreeRing.md) 检查两点式的导数和六条端线。[HingePair](../proofs/HingePair.md) 检查四段长面不等式，单面常数已从 $1.49$ 提到 $1.51$。[OneLine](../proofs/OneLine.md) 与 [Patches](../proofs/Patches.md) 用整数对原六边形和展开后的七边形重建剖分、对点和边系数，程序不对实际点位采样。

[截断罚项](../proofs/Capped.md)、[共用三角形](../proofs/Shared.md) 和[任意位置双长边](../proofs/TwoLines.md) 另需 `python3 -B papers/bulk-jumps/certificates/capped.py`、`python3 -B papers/bulk-jumps/certificates/two_lines.py`。前者复用 hinge_faces 的整数区间运算。将尺度由 $10^{12}$ 提到 $10^{14}$、$D$ 改用 $[1.04719755119659,1.04719755119660]$ 再核对，三项依次得到 $(815,7,1)$、$(11739,1329,451,5)$ 和 $343$ 个盒，含父盒。后者只检验权与剖分，不以有限抽样代替正文的格线分类。
## 参数 47 的有序最小值

从本目录执行

```bash
g++ -std=c++17 -O3 -Wall -Wextra ordered_pair.cpp -o /tmp/ordered_pair
python3 -B ordered_pair.py | /tmp/ordered_pair
```

[OrderedPair 第 5 节](../proofs/OrderedPair.md) 包含数值和取整证明。首个程序用整数区间求两个标量方程的根，结果由第二个程序按行接收。输出依次为轨道指数、区间左端、右端、第一列最小位置、第一列间隙下界、第二列最小位置、第二列间隙下界。需检查共有五行。最大网格有约十亿个反射指标，利用半周期及滚动行和，只保存两个短区间的增量。请保留断言，使用支持 128 位整数的编译器。

## 双空位和斜向位移

对 [TwoOpen](../proofs/TwoOpen.md) 从仓库根目录运行以下标准库程序。

```bash
python3 -B papers/bulk-jumps/certificates/diagonal_work.py
python3 -B papers/bulk-jumps/certificates/open_grid.py
```

第一项以严格整数区间计算沿 $\tau=6.964$ 反射线段的连续得分权差，可独立于 CenterWeight 使用。第二项在六个小网格上沿实际 $(1,1)$ 步建层，遍历全部反射位置，核对 (5)、(7)、两方向的投影、横步及墙法向。输出依次为 $M,k,g,q$、总指标数、负步数和 $2N\|\nabla_W f_0\|_\infty$。小网格只检查代数与反射实现，无穷族的得分和可行性由正文证明。

### 外部位移估计的有限核对

执行 `python3 papers/bulk-jumps/certificates/exterior.py`。对 [ExteriorMax](../proofs/ExteriorMax.md) §4 稀墙两种排及六种分数行位移，检查 9 种半径的 22,760,928 个位置，其中 2,315,980 个位置用短排补估。另在 5 组参数、5 种公因数、两种奇偶类共 396,896 个反射网格标号上直接核对相位双射与三种步，检查三个偶偶格的双重交错和恒等式。所有比较使用整数。此为有限核对，解析证明给出任意半径及一般参数的结论。

### 三角形拼接的格坐标核对

执行 `python3 papers/bulk-jumps/certificates/tiles.py`。[TileStrip](../proofs/TileStrip.md) 的构造使用八种颜色。程序对边长 $1,2,4,\ldots,128$ 的一个完整颜色周期逐条检查原单位边，涵盖两侧同时作用和一侧固定，共 283,364 项距离比较。所有比较按三角格基的整数二次型及公共分母进行，核验的是最小的递推裕量，强于正文取整后的 $2^{-53L}$。

## 孔尖侧块

运行 `python3 -I papers/bulk-jumps/certificates/face.py`，以有理数核对 [GrowingFace](../proofs/GrowingFace.md) 的几何缓冲、迭代尾项、式 (6) 的系数消去及增长幂次余量。截线选择、局部平衡及中心面的结论用解析证明。

运行 `python3 -I papers/bulk-jumps/certificates/collar.py`，直接从带力的线段及其端点分别计算两种截力与力矩，包括等高横边及反射。另核对 [CollarStress (7)](../proofs/CollarStress.md) 的方向常数和 [StartingCuts](../proofs/StartingCuts.md) 的两族斜投影平方恒等式及幂次。局部极限、全局最优性和切向链排除仍用解析证明。

运行 `python3 -I papers/bulk-jumps/certificates/signed_ports.py`，对带两种横向符号、等横坐标边和缺步的有限数据分别计算 [SignedPorts](../proofs/SignedPorts.md) 用到的节点散度、竖截线差分、原函数平方积分和逐排分部求和。这一检验只涉及代数恒等式。

[power_pressure.py](power_pressure.py) 用有理数检查 PowerPressure 中各幂的最坏端点、两项平衡及 ExteriorMesh 的截线求和系数。另检查 318474 个排号集合和整数区间，核对跨箱的端口数上界与触及例外排的层数上界。只复查有限代数与计数，几何部分见证明。

[row_repair.py](row_repair.py) 以有理斜率的勾股步测试长排和短排修补，取比所需修正略大的有理数，直接核验平方距离和墙不等式。另检查四段路径、转向奇偶性、前缀波峰和误差幂次。覆盖 1080 组余量配置、27395 条四段行程及 32220 组前缀排相位。参见 [RowIslands](../proofs/RowIslands.md)、[RowRepair](../proofs/RowRepair.md)。

[clamped.py](clamped.py) 用 5250 个精确算例检查 [ClampedCuts](../proofs/ClampedCuts.md) 中整边、部分边及截断高度的差分。[sliding.py](sliding.py) 穷举长七、取值在 $[-2,2]$ 的整数列及所有窗口宽度，共 546875 组，核对 [SlidingPorts (5)](../proofs/SlidingPorts.md) 的有符号增量，并以有理数检查 [ShellPressure](../proofs/ShellPressure.md) 的指数。上述程序不检验几何或最优性的假设。

[shift_window.py](shift_window.py) 以有理数核对 [ShiftWindow](../proofs/ShiftWindow.md) 中两种余量的限制，另检验 1208 组端点算例及 35168 组不假定单调的门槛和。

[first_unit.py](first_unit.py) 独立从横、竖尺度和两次 Cauchy 的系数计算 [FirstUnit](../proofs/FirstUnit.md) 各段幂次的最坏端点。另核对 21175 组转点选择、22801 组竖向分箱及 46656 条端排路径。执行命令为 `python3 -I papers/bulk-jumps/certificates/first_unit.py`。适用范围、实际平衡及格位的几何估计均在解析证明中给出。

[tangent_cuts.py](tangent_cuts.py) 以有理数检查 [TangentCuts](../proofs/TangentCuts.md) 的双尺度求和及 6000 组传递不等式。另在允许重复经过同盘的离散行程模型中核对 7428 条净上升路径的覆盖计算。实际切点的几何、荷载和覆盖证明见正文。

[level_work.py](level_work.py) 穷举七格三值序列和三阶三角区的独立二值投影表、起点子集，分别作 91854 项行内检查和 29982 组交并检查。还核对 [RecordWork](../proofs/RecordWork.md) 的 15876 组过渡权不等式、13122 组差分恒等式及 [LevelWork](../proofs/LevelWork.md) 的幂次。程序不对连续几何假设或全局最优性作判定。

[marked_work.py](marked_work.py) 在 10315 组二值投影与标记组合、9000 组含负值和并列的整数表上核对 [MarkedWork (6)–(8)](../proofs/MarkedWork.md) 的精确延拓。另核对 5001 个有理接触方向和 [WallThreshold](../proofs/WallThreshold.md) 的有理指数。执行命令为 `python3 -I papers/bulk-jumps/certificates/marked_work.py`。

[tangent_paths.py](tangent_paths.py) 核对 [TangentPaths](../proofs/TangentPaths.md) 的有理指数、59049 种有向格步字、25921 个分箱位置对和 59049 条有理方向链。最后一种只检验由小横向亏长恢复整数步数的步骤。

[face_lines.py](face_lines.py) 核对 [FaceLines](../proofs/FaceLines.md) 中的 50388 条凹链、6400 组同号侧向反力及截力和路径指数。存在极限面、正荷载图的几何和局部匹配都用解析证明。

[reverse_paths.py](reverse_paths.py) 分别以全路径和遍历点值核对 [ReversePaths](../proofs/ReversePaths.md) 的 36864 个有向测试和 [ReverseHeights](../proofs/ReverseHeights.md) 的 16384 个无向测试。另有 2536 个二值标号图，其中 2392 个通过的图用有理数直接复核每一条反向长度。只检查有限代数，不判断真实最优构型是否有这种标号。

[explicit_hole.py](explicit_hole.py) 用有理数及对数级数的余项核对 [ExplicitHole](../proofs/ExplicitHole.md) 的角向估计、两段输运系数和右端表宽深度裕量。运行输出中的小数仅供查看，不参与判定。

[deep_path.py](deep_path.py) 用独立的三点零空间计算检查 [RowSweep](../proofs/RowSweep.md) 中 117649 个正交条件组合及一条过渡中的 216000 个横差。又在圆孔局部格模型上检查 [CapMotion](../proofs/CapMotion.md) 的闭合、选边及 1248 组反向平方距离余量，含开度 $10^{-50}$，并用 88 个实际方向检验较小位移失效。这个局部模型只测试代数和格步，原孔形状及全局适用范围见 [ExplicitHole](../proofs/ExplicitHole.md)，完整候选运动及得分见 [DeepPath](../proofs/DeepPath.md)。

[fold_price.py](fold_price.py) 核对 [ConeRows](../proofs/ConeRows.md) 的条件路径、短表变差、[FoldPrice](../proofs/FoldPrice.md) 的整数最小化和 [FoldArray](../proofs/FoldArray.md) 的平台合并。

[paid_bridge.py](paid_bridge.py) 在整数格上检查 [MovableRays](../proofs/MovableRays.md) 的 166579 条四段路径及 32 种线号和移动类型、[EndPaths](../proofs/EndPaths.md) 的 80 个近墙转向方案，以及 [TurnPrice](../proofs/TurnPrice.md) 的平方根估计。另在 36 个小片图上核对 46293 个内部格位及 1452 个可达出口的最小过界数，见 [PaidBridge](../proofs/PaidBridge.md)。格图采用内矩形和局部截断障碍，不作真实孔边重建。

运行 `python3 papers/bulk-jumps/certificates/mirror_angles.py`，用有理数验证 [ArcSupport](../proofs/ArcSupport.md) 的长度至九的支撑字串 349524 个，保留 244 个。另查 [MirrorAngles](../proofs/MirrorAngles.md) 的反射和六次角恒等式 2412 组，以及 [RhombusCone](../proofs/RhombusCone.md) 的 50 个两腰固定例子，共 3175 条杆、45030 个平方距离。每个未固定节点重新从实际杆长及算出的压力检查平衡。这些局部例子不代表真实方形已提供了所需的边界反力。

运行 `python3 papers/bulk-jumps/certificates/local_gaps.py`，对共边三角片链精确消元，恢复 2023 个点对的投影，另核验 15625 个开端点及截断算例和 784 个幂函数次数算例。它们只检验 [WeightedKorn](../proofs/WeightedKorn.md)、[GapIntegral](../proofs/GapIntegral.md) 与 [LocalPoles](../proofs/LocalPoles.md) 的有限步骤。

运行 `python3 papers/bulk-jumps/certificates/threshold_motion.py`，用有理数检查 [ThresholdMotion](../proofs/ThresholdMotion.md) 的 1408 个无量纲前缀和接头算例，以及 [ManyGaps](../proofs/ManyGaps.md) 的 116865 次非单调数列首次穿越。仅作有限算术核对。

运行 `python3 papers/bulk-jumps/certificates/frozen_stress.py`，需要 SymPy。按有理数核对 [ReverseScore (7)](../proofs/ReverseScore.md) 的矩阵估计，用论文 I 五点分支检查 [FrozenStress (5)](../proofs/FrozenStress.md) 有无间隙的情况，另检验 64 个标量链的配方费用与递推首项。

运行 `python3 papers/bulk-jumps/certificates/jet_bases.py`，需要 SymPy。[JetBases §6](../proofs/JetBases.md) 的 16 个十二点基逐个核验首阶、二阶约束、梯度矩阵、正乘子和 66 个点对合成的线性次项，另核对论文 II 深度 2 到 11 的例子的支撑面、末端梯度及有理数递推。

[cyclic_cone.py](cyclic_cone.py) 用循环字串的全部起点直接累计每个格点的系数，在长一至六十四的 2144 个例子上检查 [CyclicCone (1)](../proofs/CyclicCone.md) 与 (4) 的位置。另以有理数核对 [SmoothedWork (11)](../proofs/SmoothedWork.md) 和路径截断的指数。

[oblique_disks.py](oblique_disks.py) 展开 [ObliqueDisks (9)](../proofs/ObliqueDisks.md) 的附加费用，核对斜条面积和例外排的幂次。用 5148 份带平移的非减短表及调和和数值界，逐个检查换回分母和 (3) 的不等式。

[ordered_disks.py](ordered_disks.py) 比较 [OrderedDisks](../proofs/OrderedDisks.md) 中补偿递推与直接枚举的 3125 组事件，检查截断后恢复的 9360 个端点不等式和 (14) 的幂次。

[square_tail.py](square_tail.py) 用原始的入、出斜向差逐排核对 [SquareTail (5)](../proofs/SquareTail.md)。共 6295336 个离散路径，其中 501172 个一次矩导数为负，2404 个二次矩导数小于 $-e$，均满足两条带费用的不等式。程序只验路径代数和指数门槛，取样极限用解析证明。

[atomic_gap.py](atomic_gap.py) 按固定上行步数的最小代价检查 [AtomicGap (3)](../proofs/AtomicGap.md) 的 23118 个全平面和 4096 个半平面短路径，另以有理数直接检查 (4) 的 8550 条接触。

[loaded_gap.py](loaded_gap.py) 对 [LoadedGap](../proofs/LoadedGap.md) 的三个角度使用 $\mathbb Q(\sqrt3)$ 坐标。各取 281 点，验全部 39340 个点对和带外相邻边、平衡及每点的受力方向。另由直射线及局部半平面正组合逐项传播速度界，三次均用 13 轮得到全部为零。

[arm_work.py](arm_work.py) 对 [ArmWork](../proofs/ArmWork.md) 中 78320 条比较路线由两条斜线求交，核对步数、奇偶性、相异性和换向的投影恒等式，再用有理数核对 2197 组分离与镜射。

[projected_mass.py](projected_mass.py) 以 117649 个整数三角形数据检查 [ProjectedMass (8)](../proofs/ProjectedMass.md)，用 264 张错列网格检查交叉项分部求和及两墙补项，以一千个有理参数核对 [OuterWork](../proofs/OuterWork.md) 的单步及总系数。

[loaded_strip.py](loaded_strip.py) 用双圆求交及实际方向的行列式组装 [LoadedStrip](../proofs/LoadedStrip.md)。取 $L=1/2$、50 至 3200 步，检查非邻点、方向排除、内点平衡和趋向 $2/3$ 的功，使用 56 位十进制数。该抽样不承担极限证明。

[gap_descent.py](gap_descent.py) 在有理数上检查 [GapDescent](../proofs/GapDescent.md) 的 5041 对单位方向、85426 组下层投影约束和 28125 个平移不变短排。

运行 `python3 papers/bulk-jumps/certificates/arc_transfer.py` 检查 [InnerArc](../proofs/InnerArc.md) 和 [ArcTransfer](../proofs/ArcTransfer.md)。在二次域坐标中逐项核对 2662 个翻转比较、两侧压力投影和斜边交换的等号。另枚举 64 个接触掩码和有限序角下的 1485 个严格递减三元转移，含支撑交叠。一般角度和全局得分方向见证明。

运行 `python3 papers/bulk-jumps/certificates/chain_cut.py` 用有理圆参量核验 [ChainCut](../proofs/ChainCut.md) 的折线两侧符号和端点延长段。检验三步的全部所选偏转，按分离筛出 2272 个额外接触，其中 1040 个对着水平尾段。程序还用分数核对 [HeavyChains](../proofs/HeavyChains.md) 的孔尖幂次及余量。

运行 `python3 papers/bulk-jumps/certificates/hex_pins.py` 检查 [HexPins](../proofs/HexPins.md) 的整数余量和锐性例子，以及 [NoShortcut](../proofs/NoShortcut.md) 的投影公式。逐一核对 2209 个向量及三种三角网格上的 19683 种面积权。实际 Delaunay 面变差的输入另由 `generic_phase.py` 检查。

[star_perimeter.cpp](star_perimeter.cpp) 检查 [StarPerimeter (2)](../proofs/StarPerimeter.md) 的四变量整数区间。检验范围为边长最大值至少 $1.1$，其余由第 3 节解析处理。两个符号、长边阈值两侧均保留，原始尺度为 $10^8$。按长边数从零到三分别需要 2919893、162545、4551、153 个盒子。用以下命令可复算。

```bash
g++ -O2 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all papers/bulk-jumps/certificates/star_perimeter.cpp -o /tmp/bulk-star
/tmp/bulk-star
```

## 外部得分修补

在仓库根目录运行 `python3 papers/bulk-jumps/certificates/wedge_transfer.py`。用有理数核查 [SmoothStrip](../proofs/SmoothStrip.md) 和 [WedgeRows](../proofs/WedgeRows.md) 的幂次、双倍网镜面、原竖差与新增高度异号时的扣宽，再检查 [WedgeTransfer](../proofs/WedgeTransfer.md) 中矩形换式处的局部步。涵盖 1200 条子网边、220160 个楔形邻步和 3034 个有符号竖差算例。程序不验证自由边拼接、极限估计或全局最优性。

另运行 `python3 papers/bulk-jumps/certificates/wing_budget.py`，检查 [WingBudget §2](../proofs/WingBudget.md) 四类路线的时间、位置和付费转点的取值区间。共 13823 组有理端点。

运行 `python3 papers/bulk-jumps/certificates/tip_balance.py`，检查 [TipBalance (3)–(12)](../proofs/TipBalance.md) 的仿射幂次、两端平均后逐排截断的符号及有理单位步上的功恒等式。共 155920 个带缺步和 330 个满接触的横移样本，不检验全局最优性。

运行 `python3 papers/bulk-jumps/certificates/grazing_ports.py`，核验 [GrazingPorts](../proofs/GrazingPorts.md) 的 6900 组带符号切口、1331 条有理单位步短链及 [VirialRemainder](../proofs/VirialRemainder.md) 的 64 个内外点划分和常数余量。

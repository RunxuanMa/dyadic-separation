# Separation, distance sums and point packings · 间距、距离和与点堆积

Runxuan Ma · Research manuscripts · 研究稿

The starting problem is to maximize the sum of pairwise Euclidean distances in a square as the required minimum separation increases. Papers I and II give exact examples and a general theory. Papers III and IV study the geometry of the feasible packings. Paper V returns to the global maximum at large populations. Paper VI proves a square-root lower bound on the number of genuine jumps along an explicit sequence. Paper VII locates continuous square-root turns for every sufficiently large population and proves that their number tends to infinity.

本系列从正方形内的距离和最大化出发。论文 I 与 II 给出精确分类和一般理论。论文 III 研究固定容器内完全卡塞的构型数量与密度，论文 IV 研究近最密堆积。论文 V 利用这些几何问题中发展出的工具，研究大点数下全局最优值的跳跃和连续下折。论文 VI 沿显式点数序列证明真跳跃次数的平方根下界。论文 VII 对每个充分大的点数定位连续平方根折点，证明这类折点的数目趋于无穷。

| Paper · 论文 | English | 中文 |
|:--|:--|:--|
| I | [Maximum Sum of Pairwise Euclidean Distances in the Unit Square Under a Minimum Separation Constraint](papers/square/UnitSquareDistances.pdf) · [TeX](papers/square/UnitSquareDistances.tex) | [最小间距约束下单位正方形内点的最大欧氏距离和](papers/square/UnitSquareDistances-zh.pdf) · [TeX](papers/square/UnitSquareDistances-zh.tex) |
| II | [Dyadic Singularities in Distance Maximization under Separation Constraints](papers/polytopes/SeparationPolytopes.pdf) · [TeX](papers/polytopes/SeparationPolytopes.tex) | [间距约束下距离最大化问题的二进幂奇异性](papers/polytopes/SeparationPolytopes-zh.pdf) · [TeX](papers/polytopes/SeparationPolytopes-zh.tex) |
| III | [The Number and Density Spectrum of Jammed Equal-Disk Packings in a Square](papers/jamming/paperIII.pdf) · [TeX](papers/jamming/paperIII.tex) | [正方形内等圆卡塞堆积的数量与密度谱](papers/jamming/paperIII-zh.pdf) · [TeX](papers/jamming/paperIII-zh.tex) |
| IV | [A sharp boundary term and stability for point packings in a square](papers/surface/paperIV.pdf) · [TeX](papers/surface/paperIV.tex) | [正方形内点堆积的尖锐边界项与稳定性](papers/surface/paperIV-zh.pdf) · [TeX](papers/surface/paperIV-zh.tex) |
| V | [Jumps and Downward Turns in the Maximum Distance Sum in a Square](papers/jumps/paperV.pdf) · [TeX](papers/jumps/paperV.tex) | [正方形内最大距离和的跳跃与向下折点](papers/jumps/paperV-zh.pdf) · [TeX](papers/jumps/paperV-zh.tex) |
| VI | [Many Jumps of the Maximum Distance Sum in a Square](papers/paths/paperVI.pdf) · [TeX](papers/paths/paperVI.tex) | [正方形内最大距离和的多次跳跃](papers/paths/paperVI-zh.pdf) · [TeX](papers/paths/paperVI-zh.tex) |
| VII | [Square-Root Singularities of the Maximum Distance Sum in a Square for Every Large Population](papers/turns/paperVII.pdf) · [TeX](papers/turns/paperVII.tex) | [正方形内最大距离和的平方根奇异性](papers/turns/paperVII-zh.pdf) · [TeX](papers/turns/paperVII-zh.tex) |

Both editions of each of [Paper V](papers/jumps/paperV-body.tex), [Paper VI](papers/paths/paperVI-body.tex) and [Paper VII](papers/turns/paperVII-body.tex) share a common source for all equations. The [build instructions](#building-the-manuscripts) cover the seven papers, two supplements and three research notes. In both languages the author declares no relevant financial or non-financial competing interests. Manuscripts and supplements distinguish written proofs from computational checks and Lean results. See the [verification record](VERIFICATION.md).

论文 V、VI 和 VII 各自的两个版本均共用正文源码。七篇论文、两份补充材料和三份研究札记均提供中英文 PDF 与源码。作者声明无与论文相关的经济或非经济利益冲突。解析论证、有限计算和 Lean 证明的范围见[核验记录](VERIFICATION.md)。

| Supplements and notes · 补充材料与札记 | English | 中文 |
|:--|:--|:--|
| I · Local comparisons for six through nine sites · 六至九点的局部比较 | [PDF](papers/square/OnlineResource1.pdf) · [TeX](papers/square/OnlineResource1.tex) | [PDF](papers/square/OnlineResource1-zh.pdf) · [TeX](papers/square/OnlineResource1-zh.tex) |
| I · Twelve sites · 十二点全区间分类 | [PDF](papers/square/TwelveSites.pdf) · [TeX](papers/square/TwelveSites.tex) | [PDF](papers/square/TwelveSites-zh.pdf) · [TeX](papers/square/TwelveSites-zh.tex) |
| II · Local fourth roots in the square · 正方形内的局部四次根 | [PDF](papers/fourth-root/SquareFourthLean-en.pdf) · [TeX](papers/fourth-root/tex/SquareFourthLean-en.tex) | [PDF](papers/fourth-root/SquareFourthLean.pdf) · [TeX](papers/fourth-root/tex/SquareFourthLean.tex) |
| V · Jumps and downward turns · 跳跃与向下折点 | [PDF](papers/square/SquareJumps.pdf) · [TeX](papers/square/SquareJumps.tex) | [PDF](papers/square/SquareJumps-zh.pdf) · [TeX](papers/square/SquareJumps-zh.tex) |
| IV–VI · Planar lattice rigidity from three reciprocal directions · 从三个倒格方向推出平面晶格刚性 | [PDF](papers/paths/phase-rigidity.pdf) · [TeX](papers/paths/phase-rigidity.tex) | [PDF](papers/paths/phase-rigidity-zh.pdf) · [TeX](papers/paths/phase-rigidity-zh.tex) |

## Paper IV · Boundary term and stability · 边界项与稳定性

For unit-separated points in a square of side $\ell$, Paper IV proves the one-sided bound
$$
N(\ell)\le \frac{2}{\sqrt3}\ell^2+\left(1+\frac1{\sqrt3}\right)\ell+O(1).
$$
The linear coefficient is sharp along a sequence. [Boundary estimates](papers/square/SquareSurface.md) and [global matching](papers/square/SurfaceMatching.md) constrain packings within a bounded deficit. Applications include unique optimal packings up to symmetry for sufficiently large members of seven staggered families and [four full-row families](papers/square/RowEndpoints.md).

这里的边长按点心所在的正方形计。一次项系数沿一列边长达到最优。上式是统一上界，逐个边长的双侧有界误差渐近式仍需另证。接近上界时，整体匹配将任意可行构型与交错格联系起来。文中区分了充分大成员的结论与尚未确定的有限截点。

## Jumps and continuous turns · 跳跃问题进展

Let $J(n)$ count interior spacings with a strict right drop of the optimal value, and $K(n)$ count continuous downward turns, including an infinite negative right derivative. Write $V(n)\le K(n)$ for the continuous turns with right derivative $-\infty$.

| Question · 问题 | Status · 结论 |
|:--|:--|
| Do arbitrarily large populations have a jump? · 是否有无穷多个不同点数发生真跳跃？ | **Yes.** The [parameter-39 sequence](papers/square/InfiniteJumps.md) has $J(n)>0$ for every sufficiently large member. **已证明。** |
| How frequently can jumps be guaranteed? · 有跳点数的分布如何？ | [Nine orbits · 九条数列](papers/paths/NineOrbits.md) give an integer with $J(n)\ge1$ in every sufficiently large $(X,1.63722 X)$ and one with $J(n)\ge c\sqrt n$ in $(X,2.32802 X)$. 自然密度仍未知。 |
| How many jumps and downward turns occur together? · 两类事件的总数如何增长？ | [Analytic estimate](papers/paths/PhaseRigidity.md) $J(n)+K(n)\gg\sqrt n$ for every sufficiently large $n$. The [Lean bound](papers/square/FiniteProof.md) has exponent $1/4$. **对所有充分大的点数成立。** |
| Can a single population have arbitrarily many different jump spacings as $n$ varies? · 同一点数下的真跳跃次数能否任意大？ | **Yes · 是。** [Paper VI](papers/paths/paperVI.pdf) gives $J(n)\ge c\sqrt n$ on the same parameter-39 sequence. |
| Do continuous downward turns proliferate through all populations? · 连续下折点数是否沿全部整数趋于无穷？ | **Yes · 是。** [Paper VII](papers/turns/paperVII.pdf) proves $V(n)\to\infty$ and hence $K(n)\to\infty$. [中文稿](papers/turns/paperVII-zh.pdf)给出每个充分大点数的平方根折点。 |
| Does $J(n)\to\infty$ through all populations? · 真跳跃次数是否沿全部整数趋于无穷？ | **Open · 待解决。** The growth rate of $V(n)$ is also open. $V(n)$ 的定量增长率也待确定。 |

[Proof and replay guide · 证明及核验说明](papers/paths/README.md) · [Full loss decomposition · 全窗口损失分解](papers/paths/WholePeak.md)

For $M+\sqrt3 k=(3+4\sqrt3)(2+\sqrt3)^{2j}$ and $n=(M+1)(k+1)/2$, the proof gives $\Theta(k)$ distinct interior jumps larger than $300/k$ in a window of width $\Theta(k^{-8})$ for all sufficiently large $j$. The [high endpoint](papers/paths/Endpoint.md) itself is a [point of continuity](papers/paths/LowPeak.md). These are research proofs with finite certificates. End-to-end Lean verification remains open.

沿同一条 Pell 序列，充分大的每一项都有 $\Theta(k)$ 个跳幅大于 $300/k$ 的跳点集中在宽度为 $\Theta(k^{-8})$ 的区间内。整个高峰窗口内，跳幅之和趋于大于 $5.7$ 的常数，最大跳幅为 $\Theta(k^{-1})$，连续损失趋于零。高峰类最大间距 $b$ 本身是连续点。证明包含有限计算证书，尚未全部形式化。

[Paper VII · Proofs and checks · 论文 VII 证明与核验](papers/turns/README.md)

Fix any positive integer $r$. For every sufficiently large $n$, there are $r$ disjoint jump-free intervals of length comparable to $n^{-2}$ in a fixed near-saturation band with a central hole. Each contains a spacing $1/m$ at which every optimizer has deletion depth one. At fixed $n,m$ the loss for an increment $h\downarrow0$ is asymptotic to $A_{n,m}\sqrt h$ with $A_{n,m}\asymp n^2$. Uniform two-sided bounds hold throughout the short right window. On the larger first compression interval the total jump loss is $o(n)$.

任给正整数 $r$，每个充分大的 $n$ 都有 $r$ 个互不相交的无跳区间，区间长度与 $n^{-2}$ 同阶。每段都包含一个整数倒数 $1/m$，该处每个最优者的删除深度均为一。固定 $n,m$ 时，右侧损失的首项为 $A_{n,m}\sqrt h$，系数与 $n^2$ 同阶。整个短右窗有一致双边估计。延伸到第一段压缩，连续下降承担首阶损失，累计真跳幅为 $o(n)$。真跳点的归一化参数若有聚点，只能是 $1/4$ 或 $1$。

A disappearing feasible component causes a jump only if no globally maximizing configuration is accessible from larger spacings. The [rigid-cell construction](papers/square/CentralRoom.md) illustrates why counting jammed arrangements alone does not determine the global jump count. Paper V's distribution law weights events by widths of supporting slope intervals.

全局最优值发生真跳跃的充要条件是，在临界间距处，没有任何一个全局最优构型可以由更大间距的构型逼近。论文 III 的卡塞构型数、卡塞半径数和论文 V 的真跳跃次数分别计数不同对象。分布定理按支撑斜率区间的宽度加权。

## Paper III · Revised draft · 第三篇修订稿

[English guide](papers/jamming/README.md) · [中文导读](papers/jamming/README-zh.md) · [Proofs and checks](papers/jamming/VERIFICATION.md) · [First draft](https://github.com/RunxuanMa/dyadic-separation/tree/f175dffaf162cacb98ca041145f76b69e67605af/papers/jamming)

## Paper I · 最小间距约束下单位正方形内点的最大欧氏距离和

[Read Paper I (PDF)](papers/square/UnitSquareDistances.pdf) · [LaTeX](papers/square/UnitSquareDistances.tex) · [Online Resource 1 (English proofs)](papers/square/OnlineResource1.pdf) · [Supplement source](papers/square/OnlineResource1.tex) · [Programs and transcripts](papers/square/supplement) · [Integer certificates](papers/square/certificates)

[中文全文 PDF](papers/square/UnitSquareDistances-zh.pdf) · [中文 LaTeX](papers/square/UnitSquareDistances-zh.tex) · [交互图谱 HTML](docs/index.html) · [下载单文件网页](https://github.com/RunxuanMa/dyadic-separation/raw/refs/heads/main/docs/index.html)

下载 HTML 后直接用浏览器打开，无需安装依赖。选择 2–9 或 12 个点，拖动间距滑块或输入数值，查看最优构型、距离和曲线和接触边。点击分支编号后可放大该段。十二点的第 VI 段宽约 0.00000010415，点击 VI 自动放大。点击“跳跃”可比较端点和右极限，点击“并列”可切换两个等值构型。支持导出 CSV 坐标和 SVG 图形。

The [interactive atlas](docs/index.html) runs offline in a browser. The 25 pieces for two through nine sites use Sections 2–8. The 12 additional pieces use the twelve-site addendum. Append `#12` to the local HTML address to open the twelve-site view directly. Run `node scripts/square-atlas.mjs` with Node.js 18+ to check the manuscript examples, transitions and sampled feasibility. These numerical checks exercise the visualization. The proof checks are described below.

For each admissible minimum separation $t$, which configurations in the unit square maximize the sum of all pairwise Euclidean distances? Paper I gives **25 analytic pieces** for two through nine sites. The atlas on page 2 shows an example from every piece. The classification distinguishes a value at a jump from the limiting value to its right.

| Sites | Pieces | Right jumps | Ties between inequivalent maximizers | Proof |
|---:|---:|---:|---:|---|
| 2 | 1 | 0 | 0 | [Small cases](papers/square/supplement/two-to-five.md) |
| 3 | 2 | 0 | 0 | [Small cases](papers/square/supplement/two-to-five.md) |
| 4 | 1 | 0 | 0 | [Small cases](papers/square/supplement/two-to-five.md) |
| 5 | 2 | 0 | 0 | [Five sites](papers/square/supplement/two-to-five.md) |
| 6 | 8 | 2 | 2 | [R6](papers/square/supplement/six.md) |
| 7 | 6 | 1 | 1 | [R7](papers/square/supplement/seven.md) |
| 8 | 2 | 0 | 0 | [R8](papers/square/supplement/eight.md) |
| 9 | 3 | 0 | 0 | [R9](papers/square/supplement/nine.md) |
| 12 | 12 | 0 | 5 | [Separate twelve-site addendum](papers/square/TwelveSites.pdf) |

For two through nine sites, Paper I, Theorem 9.1 classifies the **17 interior transitions** by the displacement and the score loss from the right limit. Twelve have square-root order and five have linear order. The second six-site jump, at $2-\sqrt2$, is followed by a square-root loss. The first six-site jump and the seven-site jump are followed by linear losses.

For two through nine sites, the article and Online Resource 1 give the proofs in English. R6–R9 link to the longer original case notes in Chinese. The full checks use Python 3.10+, XZ Utils and C++17 with support for signed 128-bit integers. From the repository root run

```sh
bash scripts/square.sh
python3 scripts/check_atlas.py
```

**Check the saved proofs directly.** Run `bash scripts/check_search.sh --test` to verify the 12 [subdivision forests](papers/square/search) for six, seven and nine sites and the separate nine-site gradient cover without building or running any search program. The checker reconstructs both children at every cut and verifies 4,325,251 leaf claims in the forests and 15 in the gradient cover. It also tests 15 damaged inputs and one valid reordering. The [report](verification/search.txt) lists all groups. For an additional byte-for-byte comparison with fresh searches, run `bash scripts/check_search.sh --regenerate`.

The atlas check uses 70-digit decimal arithmetic to detect transcription errors in the 25 panels and the transition data. The proofs use the analytic inequalities and exact integer checks. To add runtime checks for undefined C++ behaviour use `bash scripts/square.sh --sanitize`. The supplement driver compares its six outputs against archived transcripts. The five-slab check and the independent terminal and six-site certificates follow. The [verification notes](VERIFICATION.md) explain the role of each test.

## Twelve sites · 十二点全区间解析解

[English PDF](papers/square/TwelveSites.pdf) · [LaTeX](papers/square/TwelveSites.tex) · [中文证明](papers/square/TwelveSites-zh.pdf) · [中文源码](papers/square/TwelveSites-zh.tex) · [Proof programs](papers/square/twelve) · [Replay log](verification/twelve.txt)

For $0\le t\le\sqrt{34}/15$, the twelve-site maximum is continuous and strictly decreasing. The **12 analytic pieces** use 11 coordinate formulas. The half-turn solution in III returns in VII. The three intervening pieces have no nonidentity symmetry in their interiors. Page 2 of the addendum shows the contact graphs.

| Interior transition | Maximizing orbits | Leading loss to the right |
|---|---:|---|
| $s_1,s_2,s_5,s_7$ | 1 | Square root |
| $s_3,s_6,s_8,s_9,s_{10}$ | 2 | Linear, signed slope increases |
| $s_4,s_{11}$ | 1 | Linear, signed slope decreases |

Section 7 of the addendum gives strict bounds for all eleven coefficients. Paper II compares two ways to select an optimal branch. At $1/3$ the first term agrees for sixteen choices and the second term selects two mirror images. At $s_5$ the first term distinguishes the two continuations. The winning continuation lasts for $1.04153\times10^{-7}$ in $t$, approximately.

The [Lean classification](Separation/TwelveClassification.lean) proves that the eleven cuts are exactly the interior points of nondifferentiability. On $0<t<\sqrt{34}/15$, [every maximizer](Separation/TwelveAll.lean) has deletion depth one at the four square roots and zero everywhere else. The [coefficient proof](Separation/TwelveCost.lean) gives an attaining vector for the full minimization problem. These deductions use the closed rows, local regularity, feasible extensions and specified geometric and interval data from the addendum. The global cover is verified separately. See the [input list](VERIFICATION.md#twelve-site-lean-inputs). Ten and eleven sites remain open in this project.

```sh
bash scripts/twelve.sh
bash scripts/twelve.sh --sanitize
python3 -I scripts/check_twelve.py
node scripts/test12.mjs
```

## 120 sites · 120 点

[全间距的墙边接触与角点二择](papers/paths/WallRoots.md)适用于所有 $n\ge120$ 的每个全局最优构型。以间距为一单位，离墙不超过一单位的点，距离和梯度的向外分量大于 $n/1000$。未贴墙的这类点都沿接触链通向墙。每个角的开单位四分之一圆盘内，要么只有角点，要么恰有分别贴住两面墙、彼此接触的两个点。[Integer and rational checks](scripts/peak_paths/wall_roots.py) cover all positive feasible spacings, including the full unresolved interval for 120 sites. These restrictions do not decide whether an optimum is approachable from the right.

通过[双轴投影](papers/square/J120-small-spacing-zh.md)、[刚核条带计数](papers/square/J120-strips-zh.md)、[凸折线支撑点计数](papers/square/J120-support-zh.md)、[两排通道长度界](papers/paths/ShortPassages.md)、[高度不超过 $6/5$ 的七点界](papers/paths/SevenSites.md)及其[六点加强和倾角限制](papers/paths/ShallowTurns.md)、[角落的凸权堆积不等式](papers/square/J120-lenses-zh.md)、[两个方向的路径计数](papers/square/J120-arms-zh.md)、[两条通路的分量跟踪](papers/square/J120-paths-zh.md)、[小圆盘加权覆盖](papers/square/J120-kernels-zh.md)、[同一最低点的通路跟踪](papers/square/J120-passages-zh.md)和[方心面上的代价估计](papers/square/J120-central-face-zh.md)，已证明在 $0<t\le1/15$ 时，120 点的每个最优者都能由严格增距构型逼近。$J(120)$ 是否为零仍未知。

[Two projections](papers/square/J120-small-spacing-zh.md) exclude jumps up to $100/3987$ for 120 sites, with an [integer certificate](scripts/check_j120_projection.py) and an [independent check](scripts/check_j120_cross.cpp). [Strip counts for rigid cores](papers/square/J120-strips-zh.md) extend this to $1/29$ using [small triangles](scripts/check_j120_triangles.cpp) and a [potential comparison](scripts/check_j120_strips.py). [Counting supports of convex contact chains](papers/square/J120-support-zh.md) gives a [stronger exclusion through $1/25$](scripts/check_j120_support.py). [Short passages](papers/paths/ShortPassages.md) extend the [certified interval through $1/24$](scripts/check_j120_layers.py). [At most seven vertices on a shallow upper chain](papers/paths/SevenSites.md) gives a second depth bound, with [rational checks](scripts/peak_paths/seven_sites.py). [A restriction on changes of offset](papers/paths/ShallowTurns.md) lowers the count to six and forces a $30^\circ$ slope among seven vertices of height at most $3/2$. [Weighted packing in a corner and nested strips](papers/square/J120-lenses-zh.md) extend the [bound through $1/21$](scripts/check_j120_lenses.py). [Coupling horizontal and vertical crossings](papers/square/J120-arms-zh.md) gives a [certificate through $1/19$](scripts/check_j120_arms.py). [Tracking two components before merger and counting deeper supports](papers/square/J120-paths-zh.md) extends the [verified range to $4/71$](scripts/check_j120_paths.py). [Combining disk and strip bounds](papers/square/J120-kernels-zh.md) gives an [integer certificate through $1/17$](scripts/check_j120_kernels.py). [Following both arms from the same minimum](papers/square/J120-passages-zh.md) extends the [verified range through $1/16$](scripts/check_j120_passages.py). [Charging the face around the square center](papers/square/J120-central-face-zh.md) extends the [certified interval through $1/15$](scripts/check_j120_central_face.cpp).

[内部孤立构型](papers/square/J120-lock-zh.md)的 120 个点全部被锁住，但严格增距的竞争者仍能高出 23.8 分。[An exact certificate](scripts/check_j120_lock.py) separates the loss of this entire component from a global jump.

[115 点定位与五个自由点](papers/square/J120-posts-zh.md)排除六个近端点候选的整族扰动，在全部可行间距上与严格增距竞争者相差超过 0.35 分。[The integer certificate](scripts/check_j120_posts.py) allows arbitrary relocation of the other five sites.

[120 点的极短连续分支](papers/square/J120-arc-zh.md)在宽约 $3.2\cdot10^{-13}$ 的间距区间内给出限定 111 个位置时的精确最大值，右端出现 113 点刚核。[A checked arc](scripts/check_j120_arc.py) ends in a rigid core. The global comparison outside the specified neighborhoods remains open.

[另两个 113 点刚核](papers/square/J120-diamond-zh.md)在各自邻域内都不能增距，其中一个被严格增距者超过 0.2154 分以上。[A displacement certificate](scripts/check_j120_diamond.py) covers all seven remaining sites without prescribing their locations. The higher-spacing candidate still needs a global upper bound on its strict competitors.

[补全时不可省略的三个位置](papers/square/J120-completion-zh.md)把 A 的 113 点匹配半径从 $10^{-5}$ 扩大到 $.00147$，另外七点仍可任意重排。单独删去三个指定位置中的任意一个，都有邻近的 119 点严格增距例子，均不能在方形内补点。[An integer replay](scripts/check_j120_completion.py) rules out every strict 120-site competitor in this larger neighborhood. The global comparison remains open.

[三角形上的平方和证书](papers/square/J120-moments-zh.md)把逐点匹配半径为 $2/5$ 个格距的整网类得分压到 $4057.172$ 以下，低于上述较右候选的 $4058.9408$。[An integer check](scripts/check_j120_moments.py) excludes full mesh matches. Competitors outside all these matches remain to be bounded.

[相邻空盘](papers/square/J120-neighbors-zh.md)给出进一步的必要条件。在该间距上，得分达到 $4058.86$ 的每个构型，在模板的每种正方形对称像中都须留下两个相邻的半径 $0.28$ 的空盘。[An independent-set exclusion](scripts/check_j120_neighbors.py) allows 42 specified labels to be left completely free, provided the other 78 disks are occupied.

[近墙受力](papers/square/J120-outward-zh.md)和[墙链与整盘恢复](papers/square/J120-nets-zh.md)证明，在 $t\ge1/9.643434$ 时，若 120 点逐点局部最优且覆盖半径小于 $t(\sqrt5-1)/2$，则三角网为标准交错网，得分严格低于 $4055.922$。故若候选 A 的右迹不低于该候选，右侧足够近的每个最优者都要有更大的空圆。[Force estimates](scripts/check_j120_outward.py) and [integer LP checks](scripts/check_j120_nets.py) with [support directions](scripts/j120_nets.json) use no assumed orientation, matching or tighter wall band. The large-hole case remains open.

[逐层反射](papers/square/J120-ribbons-zh.md)允许十二排间的十一层各自选错位方向。在边长 $9.643434$ 中，若各面半径至多 $.72$，墙链深度与等距半径至多 $.63$，则全部 $2048$ 种连接都有 $S<4056.528$。这里还要求面保向、墙链投影递增。[One integer certificate](scripts/j120_ribbons.b85) and [its checker](scripts/check_j120_ribbons.py) use reflection-invariant polynomials on shared rows.

[边界带与七片内点](papers/square/J120-collar-zh.md)在 $t\ge1/9.643434$ 的逐点局部最优者中给出更具体的限制。按 $1/t$ 放大，若宽 $2r_0$ 的边界带覆盖半径小于 $r_0=(\sqrt5-1)/2$，则内点的 $\sum(6-k)\le0$，其中 $k$ 是相邻面数。若得分达到 $4056.528$，则全盘覆盖半径超过 $1/(2\sin 50.75^\circ)$。[The integer check](scripts/check_j120_collar.py) with [interior directions](scripts/j120_collar.json) forces a vertex of degree at least seven when the covering radius is also at most $1/\sqrt2$.

[近端部的四墙切换数](papers/square/J120-switches-zh.md)证明在 $9.49\le L\le9.519696$、边界带覆盖半径小于 $r_0$ 时，逐点局部最优者在四墙上的最近站点共切换 40 或 41 次，每墙 9 至 11 次。这里不限制内点度数。[Interval verification](scripts/check_j120_switches.cpp) uses a separate bound for triangles away from the walls. This counts nearest-site changes along the boundary, independently of jumps in the optimum value.

[单墙面积下界](papers/square/J120-forty-zh.md)在相同条件下排除 41，因而总数恰为 40。各墙步数排序后只剩 $(9,9,11,11)$、$(9,10,10,11)$ 和 $(10,10,10,10)$。[The integer check](scripts/check_j120_forty.py) splits the cost of both faces incident to a shared corner diagonal. The covering condition remains a hypothesis.

[可插入位置与换点得分](papers/square/J120-exchange-zh.md)证明对 $t\ge1/9.643434$，按 $1/t$ 放大后，若离方心 $r\ge2.32$ 处还能加一点，则换点能使单位正方形得分提高超过 $.05+3.35(r-2.32)$。因此距全局最优至多 $.05$ 的构型在距墙 $2.42$ 的带内覆盖半径严格小于一。[Rational checks](scripts/check_j120_exchange.py) verify the constants. An insertable point at equality in a right-trace limit requires a separate comparison, which is included.

[五度内点与覆盖半径间隙](papers/square/J120-cones-zh.md)证明在 $t\ge(\sqrt{482}/209)\sqrt{1-2\cdot10^{-7}}$ 时，把正方形放大到边长 $9.519696$，覆盖半径在 $[.578,.60]$ 的构型不存在。更小覆盖半径给出完整交错格的定量匹配。[The cone and boundary tests](scripts/check_j120_cones.py) and [the energy certificate](scripts/check_j120_chart.py) with [integer data](scripts/j120_chart.b85) exclude a jump caused by these packings just below the grid spacing. Larger holes remain open.

[空圆、墙上转向和三角网](papers/square/J120-disk-zh.md)证明放大 $9.643434$ 倍后，单位分离且原得分至少 $4055.922$ 的 120 点必须有覆盖半径大于 $.5955$，并给出靠墙与内部的分项限制。[Boundary words](scripts/check_j120_wall_words.py) recover a triangular disk under small covering radii. An [integer certificate](scripts/check_j120_disk.py) with [Gram data](scripts/j120_disk.b85) bounds its score without assuming proximity to ideal sites.

[四条墙链的精确开口代价](papers/square/J120-pinwheel-zh.md)给出 $L=8+\sqrt3$ 处的一个局部最优者。倒间距减少 $\epsilon$ 时，邻域最优得分损失为 $K\sqrt\epsilon+O(\epsilon)$，$169.16367970<K<169.16367972$。[An integer certificate](scripts/check_j120_pinwheel.py) with [position and dual data](scripts/j120_pinwheel.json) verifies the unique leading motion and a strict path through $\epsilon=.00022$. Global optimality at this spacing is open.

[两行联合估计](papers/square/J120-two-rows-zh.md)将短边限制加强到单一开矩形。放大 $9.643434$ 倍后，单位分离的 120 点若没有一对点同时满足横差小于 $.9935$ 且纵差小于 $.8037$，原得分至多为 $4058.35923$。[An integer calculation](scripts/check_j120_two_rows.cpp) bounds all pairs of neighboring rows, including continuous offsets within every box. Mixed orientations remain open.

[短边的方向](papers/square/J120-directions-zh.md)给出不预设标号的限制。能追平菱形刚核 A 的构型在两种轴向中都必须有长度小于 $1.341$ 个格距且与三角格三方向的角距均大于 $6.5^\circ$ 的点对。[The path checks](scripts/check_j120_directions.py) recover the entire staggered labeling from two exclusions on coordinate differences.

[方形环面上的有限刚性](papers/paths/SquareTorus.md)与[一次换边定理](papers/paths/OneFlip.md)给出参数 2、$k\ge11$ 的两族方形环面最密堆积及唯一性。对普通正方形内的 120 点，在完整交错格间距，墙带投影并反射后若满 418 点就只能是原格。反射后损失更多点的竞争者还有待排除。

[Period and energy checks](scripts/peak_paths/square_torus.py) and [defect bounds](scripts/peak_paths/one_flip.py) apply to the square flat tori of populations $2Mk$ and $Mk$, starting with 418 and 209. The full endpoint comparison for 120 sites in the ordinary square remains open.

[120 点交错格的隔离半径](papers/square/J120-reflections-zh.md)给出不要求反射后满格的局部唯一性和严格增距结论。逐点偏移可达四分之一格距，也可只检查指定的 78 个小盘。[The integer check](scripts/check_j120_reflections.py) uses all 209 diagonal edges along one reflected path. Packings with neighboring vacant disks can still escape this test.

[有限正方形的点数上界](papers/square/J120-capacity-zh.md)给出 $200/23\le L<400/39$ 时 $N(L)<2L^2/\sqrt3+(1+1/\sqrt3)L+1$，适用于任意单位分离集。[An integer interval certificate](scripts/check_j120_capacity.cpp) gives $T_{120}<0.1053559$ and $T_{121}<0.1048866$. At the full 120-site mesh spacing every packing covers the square within distance $0.1048866$.

[只看四条边界链](papers/square/J120-frame-zh.md)即可在完整交错格间距判定一类构型的唯一性，并在紧邻的较小间距排除含这些链的最优者发生真跳。选定的 40 点只限制法向深度及沿墙顺序，其余 80 点的位置全自由。[An exact check](scripts/check_j120_frame.py) supports the boundary criterion. The triangulation and row estimates force all 120 sites within $0.18$ lattice spacings of their labels. Competitors lacking the boundary chains are still open.

[截短的 Voronoi 胞元与距离和](papers/square/J120-cells-zh.md)给出无需匹配假设的墙带条件。取 $L=9.643434$，在间距至少 $1/L$ 时，若到边界距离小于 $1/(2L)$ 的点至多 26 个，得分严格低于 $4058.2$。[The certificate](scripts/check_j120_cells.py) uses [123 weighted orbits](scripts/j120_wall_measure.txt). [墙上间隔与投影缩短](papers/square/J120-wall-gaps-zh.md)进一步给出，间距至少 $1/9.519696$ 时，到边界距离小于 $1/(2\cdot9.519696)$ 的点至少有 30 个。At the full staggered spacing this is sharp. [An exact check](scripts/check_j120_wall_gaps.py) accounts for the shortening of projected edges. The global jump comparison remains open.

[短边与反射轴](papers/square/J120-short-edges-zh.md)在同一固定墙带记点数为 $b$，双浅点数为 $c$。若 $2b+c\le62$，则 $(b,c)=(30,2)$，两个角必须相对，全体点均有完整交错格标号。在 $t_0=\sqrt{482}/209$ 这给出该类唯一性，在 $t_0\sqrt{1-2\cdot10^{-7}}\le t<t_0$ 排除含该类最优者的真跳。[The interval check](scripts/check_j120_short.py) allows separation loss on projection. The case $2b+c\ge63$ remains open.

## Jumps for large populations · 大点数下的跳跃与向下折点

[Paper V (English)](papers/jumps/paperV.pdf) · [论文 V（中文）](papers/jumps/paperV-zh.pdf) · [English research note](papers/square/SquareJumps.pdf) · [Chinese research note (PDF)](papers/square/SquareJumps-zh.pdf) · [XeLaTeX](papers/square/SquareJumps-zh.tex) · [Finite proof in Chinese](papers/square/FiniteProof.md) · [Proof scope](VERIFICATION.md#square-jumps)

Let $J(n)$ count interior spacings with $F_n(t)>F_n(t+)$ and $K(n)$ count continuous points where the left derivative exceeds the right derivative, including right derivative $-\infty$.

**Infinitely many populations have a genuine jump.** The [proof in Chinese](papers/square/InfiniteJumps.md) takes
$$
  M+k\sqrt3=(3+4\sqrt3)(2+\sqrt3)^{2j},\qquad n=(M+1)(k+1)/2 .
$$
For every sufficiently large $j$, an explicit interior spacing $t_j<T_n$ satisfies $F_n(t_j)-F_n(t_j+)\ge1/(100k)$. The argument compares an attainable score with every strictly more separated packing. See the [proof dependencies and finite checks](VERIFICATION.md#infinitely-many-populations-with-jumps). This is an analytic proof with integer interval checks. The full result has no Lean replay here. The subsequent [Paper VI](papers/paths/paperVI.pdf) proves $J(n_j)\gg\sqrt{n_j}$ using the [score intervals and induced rotation](papers/paths/ScoreSteps.md). Divergence over all integers remains open.

* **Lean results.** At any jump, $1/100<t\sqrt n\le 2+t$. The loss per unordered pair is at most $24t\le96/\sqrt n$. The [transport proof](Separation/JumpSize.lean) uses a pair of thin strips and a maximum-cardinality packing. For every sufficiently large square grid a strictly feasible competitor gains at least $n^2/(2\cdot10^{11})$ in the unordered sum. [Staggered rows](Separation/JumpLocal.lean) give arbitrarily many distinct internal spacings with disappearing isolated configurations at a single population.
* **Global count in Lean.** For every sufficiently large $n$, $J(n)+K(n)\ge c n^{1/4}$ for some absolute $c>0$. The [unconditional theorem](Separation/JumpGrowth.lean) uses finite grids to prove the approximation and curvature estimates. Consequently $\max(J(n),K(n))\to\infty$.
* **Separating genuine jumps in Lean.** Let $V(n)$ count continuous turns with right slope $-\infty$ and $L(n)$ sum the losses in finite slope at the other downward turns. The [weighted bound](Separation/JumpBalance.lean) gives $J(n)+V(n)+L(n)/(B n^{9/4})\ge c n^{1/4}$ for absolute $B,c>0$ and all sufficiently large $n$. Along a subsequence with $V=o(n^{1/4})$ and $L=o(n^{5/2})$, this forces $J=\Omega(n^{1/4})$. Existence of such a subsequence is open.
* **Local test in Lean.** In a fixed dense range the [localized bound](Separation/JumpWindows.lean) holds on every subinterval. It counts each finite loss of slope $\Delta$ with weight $\min(1,\Delta/(B n^{9/4}))$. A [sufficient condition on one interval](Separation/JumpSubsequence.lean) implies $J(n_k)\to\infty$ along a strictly increasing subsequence. The two global little-o conditions would imply this condition on every fixed subinterval of the range.
* **Distribution in Lean.** For each spacing take the slopes of lines supporting the graph from above on one fixed band. Sum their widths over jumps and over continuous downward turns in a subinterval, using slope unit $n^2/d_n$ where $d_n=\sqrt{\rho/n}$. The [combined mass](Separation/JumpLaw.lean) converges uniformly over all subintervals of an interior band, with error $O(n^{-1/4})$. The limit is additive and comparable to interval length. [Four samples](Separation/JumpSamples.lean) recover this limit. If $J=o(n^{1/4})$ along a subsequence, continuous turns alone converge to the same law. [Sections 10 and 11](papers/square/FiniteProof.md) explain the deficit criterion and why every optimizer at a counted spacing has an oblique contact for $n\ge10^{22}$.
* **Directions in Lean.** At an interior jump with $(\sqrt3/2)nt^2\le 1-\varepsilon$ for fixed $\varepsilon>0$, every rigid core of every optimizer needs $\Omega_\varepsilon(\sqrt n)$ distinct unoriented contact directions. The [quantitative theorem](Separation/JumpDirections.lean) uses a [finite exchange](Separation/JumpSwapDisk.lean) and [vertical cuts](Separation/JumpSlicePair.lean). The [alternative analytic proof](papers/square/Directions.md) uses a central face and also treats nearly straight chains.
* **Analytic tests for a single jump.** [Local exchanges](papers/square/PopulationThreshold.md) estimate the gain from adding a point for both the maximum and its right limit. On a fixed interior band close to saturation, the [combined width with triangular weights](papers/square/TurnTransport.md) grows strictly from $n$ to $n+1$ at the same physical spacings and slope units for large $n$. If the continuous contribution fails to grow, $n+1$ has a jump there. A [finite test](papers/square/LocalJumpTest.md) also detects jumps missed by a supporting line on the band. These proofs have no Lean formalization. It is open whether these particular tests succeed for infinitely many populations.
* **Contact motion near the packing limit.** The [force balance](papers/square/ContactFlow.md) gives monotone contact paths between opposite walls. Comparing [successive packing limits](papers/square/TerminalWindows.md) accounts for the value lost in the last interval for each population. The [rotation bound](papers/square/ContactRotation.md) shows that, for every sufficiently large $n$, the final $O(1/n)$ in physical spacing must contain a jump or a smooth interval on which every optimizing branch has a contact angle with $|d\theta/d\log t|>1$. A feasible family shows why near-hexagonal order and full rank alone allow such motion. These results have analytic proofs.
* **Global comparisons near maximum spacing.** A [disk rearrangement](papers/square/SurfaceExchange.md) proves an empty disk of radius at least a constant times $n^{-1/4}$ for every optimizer at $t=(1-L/\sqrt n)d_n$, $10\le L\le2000$, including optimizers on the right limit set. This gives a uniform upper bound $(0.07700815)n^{3/2}$ on individual jumps there for sufficiently large $n$. The [rotation estimates](papers/square/RotationBudget.md) imply at least 141 jumps **if** the total loss on rapid rotation intervals in $[(1-2000/\sqrt n)d_n,T_n)$ is at most $7n^{3/2}$. They also give a test for a single jump on a movable interval of length 17 in $L$. Whether infinitely many populations pass either test remains open.
* **Motion near the central disk and the walls.** Over any length 17 in $10\le L\le2000$, the [empty radius](papers/square/CentralChains.md) grows by more than $0.06 n^{-1/4}$ between the two ends, even for independent choices of optimizers. The [exterior rotation estimate](papers/square/ExteriorRotation.md) removes all angular rates in the central square. In the absence of jumps, a small exterior contribution forces $\Omega(\sqrt n)$ switches between distinct configurations with equal scores. A [wall test](papers/square/WallChains.md) uses contact paths within 7% of the sides. Section 6 of the exterior estimate gives a sufficient condition for unbounded $J(n)$ using distinct windows from nearby populations. These conditions remain to be verified for the optimizers.
* **Motion forced by the central hole.** A [local exchange estimate](papers/square/HoleRate.md) gives the [leading term of the minimum RMS displacement](papers/square/HoleTransport.md) between any two optimizers in this window. It depends on the difference in areas of their central empty disks. For a continuous optimizing choice on a length-17 interval, [some positively loaded edge](papers/square/AngularGrowth.md) must reach $|d\theta/d\log t|\ge c n^{1/24}$. This conclusion also holds under the stated bound on the contribution of switches. The [velocity](papers/square/VelocityGap.md) and [two-axis projection](papers/square/ProjectionGap.md) estimates bound the angular motion needed to avoid a jump. The contribution of [equal-score switches](papers/square/SwitchLocalization.md) is still an open part of this problem.

### Static certificates and staggered rows · 静态证书与交错满排

[Half-plane counts and reference sets](papers/square/MirrorCompetitors.md) give independent integer certificates for the three known jumps at six and seven sites. [Weighted packing capacity](papers/square/StaticCapacity.md) relates jumps for neighboring populations at the same spacing.

For nearly saturated **horizontal full rows** with enlarged side $m+d$ and $0<d<1/2$, [rigid core classification](papers/square/ResonantCores.md), [row phases](papers/square/RowPhase.md) and [two moving fronts](papers/square/MovingFront.md) leave four possible values of $(2m+1)^2-3k^2$, namely $1,6,9,13$. Here $k+1$ is the number of rows. [Two consecutive gaps](papers/square/TwoStep.md) rule out strict improvements in spacing for these four values under a row variation bound. For four other Pell families, [small bends](papers/square/BentRows.md) lose at least $c\sqrt n$ in score, while a moving front gives a strict competitor gaining at least $cn$. This demonstrates the need to check competitors beyond the local class.

[Fourteen exact examples](papers/square/FrontExamples.md) give rational point sets with minimum distances above the corresponding entries of the [Packomania square table](https://packomania.com/csq/csq.html) dated 30 November 2026. A separate choice of coordinates at each population improves both spacing and score over the straight array. The [integer checker](scripts/check_front_examples.py) can export either point set.

### Vacancies and unequal rows · 局部缺口与非等长排

For any fixed triangular lattice of spacing $t$, [a rigid core](papers/square/Vacancy.md) has at least $1/(100t)-2$ sites off that lattice. For $t<1/2$ at least one such site lies within $5t/2$ of a wall. [The cyclic moving fronts](papers/square/FrontLock.md) contain no rigid subcore even when they use all the height available.

Order the distinct horizontal levels of a core. Suppose each contact joins sites on one level or on two consecutive levels, possibly after interchanging the axes. The [classification](papers/square/MixedRows.md) allows arbitrary gaps and row lengths and leads to [full rows](papers/square/UnequalRows.md) or a [checkerboard](papers/square/TightRows.md). A [periodic displacement along the diagonals](papers/square/DiagonalWave.md) leaves 34 candidate checkerboard sequences for large populations. [Averaging the squared displacements](papers/square/ResidualRows.md) reduces this list to seven. The [population bound](papers/square/RowPopulation.md) gives at most one jump with such a witness for each sufficiently large $n$, and $O(\log N)$ in total through $N$. It does not cover cores with contacts skipping levels in both directions. The [endpoint results](papers/square/RowEndpoints.md) below reduce this class to finitely many populations. The [infinite sequence](papers/square/InfiniteJumps.md) requires contacts skipping levels along both axes.

[Nine further rational packings](papers/square/WaveExamples.md) improve on the corresponding minimum distances in the same table. Each also beats the original checkerboard in both spacing and distance sum. See the [reproduction commands](VERIFICATION.md#vacancies-and-unequal-rows).

### Contacts that skip levels in both directions · 双向跨层接触

[Alternating folds in both directions](papers/square/CrossFold.md) give rigid configurations at interior spacings for $\Theta(\sqrt N)$ distinct populations up to $N$ within the specified family. A positive stress certificate reduces the infinite family to 288 symbolic cases. At each sufficiently large member a moving front has strictly larger separation and score. [Four direct checks](scripts/check_cross_nodes.py) also verify the equilibrium and score comparison at 672, 780, 1672 and 2900 sites. A [corner vacancy](papers/square/CrossDomain.md) gives a second infinite family with room for an extra point. The strict competitor wins for every feasible placement of that point.

[Deletion and rearrangement](papers/square/CrossExchange.md) extend the score exclusion to a neighborhood of selected folded arrays, with a separation window for every large population. [Boundary defects](papers/square/LatticeBoundary.md) must reach the interior even if any number of wall sites can be changed, assuming the core itself is within a perimeter term of triangular density. The [endpoint comparison](papers/square/CrossScore.md) gives a sufficient test for a genuine jump using the geometric median. Infinitude follows by a [different construction](papers/square/InfiniteJumps.md). See [verification](VERIFICATION.md#contacts-that-skip-levels-in-both-directions).

### Central cavities and the geometric median · 中央空洞与几何中位点

For **every sufficiently large** $n$, [a square array of rigid cells](papers/square/CentralRoom.md) gives at least $c\sqrt n$ distinct interior spacings with a rigid core and at least $cn$ independently movable sites. Some holes contain seven locked sites. Others can be left open. Every filling of this skeleton loses at least $c_0n^2$ in score to a strictly more separated configuration. These spacings count losses of feasible components. A jump also requires a score comparison in the other direction.

![Two mobile sites or seven locked sites in the same cavity](docs/central-room.svg)

[A different central deletion](papers/square/HollowCore.md) admits a free site at the geometric median. [Continuing a moving front into a second round](papers/square/TwoWaves.md) excludes the full alternating arrays throughout the angle range, including the central deletions and fillings specified there. [A bound from pair distances](papers/square/DistanceDefect.md) also applies to perturbed skeletons. [The geometry of a central face](papers/square/HoleRigidity.md) gives necessary conditions on a core in an actual optimum near triangular density.

[Removing two or more sites](papers/square/MedianGain.md) gives an endpoint jump test. The proof uses a [sharp local insertion bound from a regular nonagon](papers/square/Nonagon.md). [Counting in rectangles](papers/square/MedianRectangles.md) rules out meeting the original radial threshold by taking the number of deletions to infinity when the two capacities differ by a bounded amount. The [Pell comparison](papers/square/InfiniteJumps.md) establishes infinitude without this deletion test. See [verification](VERIFICATION.md#central-cavities-and-endpoint-tests).

## Where can large populations jump?

For every sufficiently large $n$, **every global maximizer has no rigid core when $0<t\sqrt n\le 0.401$**. The [midpoint theorem](papers/square/MidpointTransition.md) identifies the unique density at which the four corner regions of the continuous optimizer meet. It bounds the liminf of $t\sqrt n$ along any sequence of genuine jumps with $n\to\infty$ by at least $0.40105$. A [short analytic proof](papers/square/HoleObstruction.md) gives a smaller interval without computation.

For the remaining densities, [local replacements at the walls](papers/square/EndpointObstruction.md) force chains of any prescribed fixed length or distortions in two successive steps. At a fixed interior density, [propagation of contact directions](papers/square/TraceClasses.md) gives a lower bound on the number of faces with at least five sides along a curved central boundary. Along any nonstraight smooth arc of the limiting central face inside the square, [a local count of neighbors](papers/square/GrainBoundary.md) forces $\Omega(\sqrt n/\log n)$ original sites outside that face to have fewer than six neighbors within $1.01t$. These estimates allow nonperiodic configurations. [Verification and scope](VERIFICATION.md#midpoint-and-remaining-candidates)

The midpoint threshold concerns the continuous density. The existence of discrete jumps approaching that particular threshold remains open. The infinite sequence below approaches the packing limit.

## Defect exchanges and the seven checkerboard families

[Local replacements](papers/square/DefectExchange.md) give a jump height bound of $O(\sqrt n\log^2 n)$ in a shrinking band about the midpoint transition. [An exposed seam](papers/square/ExposedSeam.md) admits an explicit 18-site move. In a [480-site test](scripts/check_boundary_exchange.py), this move alone increases the unit-square distance sum by more than 1.0586. Fixing both outside rows can prevent every finite replacement along the same seam.

For the seven families, a feasible rival must [break some short edges under every matching](papers/square/ResidualModes.md) and [escape thin bands in both directions](papers/square/CheckerComparison.md). The [reflection theorem](papers/square/ReflectedCapacity.md) gives a sharp count of $2Mk$ sites per period. It proves uniqueness at equality for the seven families under the population condition stated there. A [score estimate](papers/square/CheckerScore.md) controls the total distance difference in terms of the shortfall in this count. For a bounded shortfall, [a reduction to two boundary problems](papers/square/BoundaryReduction.md) excludes changes supported in the bulk or along a wall with unit pitch in the limit.

The [directed edge inequality](papers/square/WallFlux.md) rules out both remaining half-plane and corner replacements, including square-summable tails. The bottom wall recovers the half unit lost at a missing corner by measuring a phase modulo one. Consequently every sequence of inequivalent feasible rivals to the seven families must have reflection shortfall tending to infinity.

The [square packing estimate](papers/square/SquareSurface.md) bounds the number of unit-separated sites in a square of side $\ell$ by $2\ell^2/\sqrt3+(1+1/\sqrt3)\ell+O(1)$. The linear coefficient is attained along a sequence. Within a fixed additive constant of this bound the sum of the longest-edge excesses of the interior triangles is bounded, with summable errors in the two types of wall chains.

[Global matching](papers/square/SurfaceMatching.md) uses this estimate without a hypothesis on the reflection shortfall. Within a bounded deficit the side satisfies $2\ell=M+O(1/\ell)=\sqrt3 k+O(1/\ell)$ for integers $M,k$, and the population is at most $\lceil(M+1)(k+1)/2\rceil$. At equality every packing matches the corresponding checkerboard with maximum displacement tending to zero. Consequently **all seven checkerboard families attain the packing endpoint** for every sufficiently large member, uniquely up to symmetry. These spacings are excluded from the interior jump count.

[Matching with a growing deficit](papers/paths/LatticePhases.md) and [planar lattice rigidity](papers/paths/phase-rigidity.pdf) show that for each fixed $0<\beta<1/2$ precisely $\Theta_\beta(X^{2\beta})$ integers in $(X,2X]$ admit any feasible spacing with $P(1/t)-n\le n^\beta$. The count concerns feasibility alone. The problem for all populations requires spacings outside these windows.

The [full row endpoint proof](papers/square/RowEndpoints.md) also settles the four remaining values $1,6,9,13$ without imposing a row condition on competitors. Together these results strengthen the logarithmic bound above to **finitely many populations with a jump witness having a core that skips no levels along one axis**. For every sufficiently large population, each core of each jump witness must have contacts skipping levels in both coordinate directions.

With one fewer site, [the vacancy location](papers/square/VacancyPhase.md) changes the attainable spacing. In a sequence with $3k^2-M^2=3$, a neighborhood of a central deletion disappears at a strictly interior spacing. An explicit off-center deletion permits a larger separation. The [single-vacancy score comparison](papers/square/VacancyScore.md) gives a strict gap above $0.08$ over every more separated rival that admits a matching with vanishing maximum error after a single interior deletion far from the walls. The remaining global question concerns rivals outside that class.

[Locating the deficit](papers/square/VacancyLocation.md) excludes every macroscopic location except the center. If removing one site from the full triangular lattice permits no nontrivial repacking with a square-summable tail, then this sequence gives **infinitely many genuine jumps**. This is a conditional result. The hypothesis includes the finite rearrangements of the one-vacancy strong solidity problem.

In any counterexample to this hypothesis the [Delaunay degree deviations](papers/square/VacancyDegrees.md) can be paired along paths of total length at most six edges. At most six edges have length at least $\sqrt2$.

An independent [two-peak construction](papers/square/TwoPeaks.md) keeps the full population and takes $3k^2-M^2=39$. Two packing classes have different limiting separation maxima after rescaling. Near the lower peak the score falls by more than five over a spacing range of width $o(k^{-5})$. The remaining competitors at the lower peak have four equal atoms in the limiting phase measure.

Among these competitors a [second limiting argument](papers/square/PeakSeparation.md) forces a consecutive phase gap of exactly $(9+\sqrt3)/39$. The equally spaced four-atom construction therefore cannot be strictly improved in separation in its own neighborhood.

[Localization on the finite grid](papers/square/PeakLocalization.md) bounds the first moment in integer steps about four indices. One pair differs by a horizontal step up to bounded error in the diagonal step number. Away from the walls its reflection accounts for the other pair.

The [final comparison](papers/square/InfiniteJumps.md) includes the tangential score of sites on the boundary. Its horizontal second difference permits three choices of shift. Copying a shifted site half a period away produces a strict score advantage at the same separation. This proves a genuine interior jump on every sufficiently large member of the sequence.

## Local fourth roots in the unit square · 正方形内的局部四次根

[English research note](papers/fourth-root/SquareFourthLean-en.pdf) · [Chinese research note (PDF)](papers/fourth-root/SquareFourthLean.pdf) · [Lean proofs and certificates](papers/fourth-root/) · [Verification scope](VERIFICATION.md#square-fourth-roots)

The maximum over a sufficiently small fixed neighborhood has a fourth-root loss in the ordinary spacing increment $h$. The [sixteen-site example](papers/fourth-root/Separation/Fourth16Jet.lean) at $s=\sqrt{8}/(6+2\sqrt{3})$ has leading coefficient $1.1441725686\ldots$. The [nineteen-site example](papers/fourth-root/Separation/Fourth19Coeff.lean) at $s=2-\sqrt{3}$ has coefficient $6.848535750175\ldots$. Both coefficients are proved exactly in Lean.

**The global existence question remains open.** [Strictly feasible competitors](papers/fourth-root/Separation/FourthExclusion.lean) beat both examples. A global fourth root would require every right-trace maximizer to have at least two independent pair-load vectors and at least $2n+2$ active unordered contacts and wall incidences in total.

## Dyadic Singularities in Distance Maximization under Separation Constraints

**Paper II · 间距约束下距离最大化问题的二进幂奇异性**

[Read Paper II (PDF)](papers/polytopes/SeparationPolytopes.pdf) · [中文全文 PDF](papers/polytopes/SeparationPolytopes-zh.pdf) · [中文 LaTeX](papers/polytopes/SeparationPolytopes-zh.tex) · [LaTeX](papers/polytopes/SeparationPolytopes.tex) · [Literature and proof audit](papers/polytopes/AUDIT.md) · [Numbered results and Lean proofs](papers/polytopes/AUDIT.md#numbered-results-in-sections-15)

The companion paper treats a compact full-dimensional polytope in dimension at least two. For a positive interior spacing $s$, let $D(h)=F(s+)-F(s+h)$. Either $D$ vanishes locally, or its leading exponent is $2^{-k_*}$, with $k_*$ the least deletion depth among all maximizers on the right trace. The bound $k_*\le n-1$ is attained by a unique global orbit in dimension $n-1$ for every $n\ge3$. This construction varies the dimension. The general rate proof is independent of the square computations.

**Application to the square.** Corollary 5.3 gives $k_*\le1$ for $2\le n\le9$ at every positive interior separation. Equality occurs at exactly the twelve square-root transitions. A fourth root in the optimal right-hand loss in the square would require at least ten sites. This bound concerns the minimum on the right trace and limits of global right-hand optimizers. Section 5.2 solves the coefficient problem for five sites, six sites after a jump and three sites in a trapezoid.

The [formal proof](Separation/SquareDepth.lean) uses the winning branch and its regularity from Paper I. Lean verifies the chart estimates, the positive normalized limits and the deletion-depth implication. The global comparisons in Paper I use analytic arguments and integer certificates. The three geometric reductions are given in Paper II and Lean checks the [reduced minima](Separation/WorkedJets.lean).

### Checking the Lean proofs

[GitHub Actions runs](https://github.com/RunxuanMa/dyadic-separation/actions/workflows/lean.yml) · [Workflow](.github/workflows/lean.yml) · [Verification record](VERIFICATION.md#paper-ii)

With elan installed, the following commands reproduce the source build, audit, kernel replay and index checks locally.

```sh
set -euo pipefail
lake update
lake exe cache get
lake env bash scripts/recheck.sh --kernel | tee /tmp/dyadic-lean.log
python3 -I scripts/check_paper_ii.py
python3 -I scripts/check_paper_ii.py --live /tmp/dyadic-lean.log
```

The workflow uses an Ubuntu runner with a fresh checkout and read-only repository access. It verifies the Lean 4.24.0 distribution digest and Mathlib v4.24.0 revision, then retrieves only the imported external modules and their dependencies. Project objects are built from source. The script uses an empty temporary directory, treats warnings as errors, audits 454 declarations and runs the kernel on the objects just built. The optional `--live` input to the index checker connects this run to the paper and the saved counts.

| Result | Main file |
|---|---|
| Closed feasible interval, both traces including zero and strict decrease | [Value](Separation/Value.lean) and [Characterizations](Separation/Characterizations.lean) |
| Ordered-field descriptions of both optimizing families and local maxima | [ValueGraphs](Separation/ValueGraphs.lean) and [LocalGraph](Separation/LocalGraph.lean) |
| Quantifier elimination by sign tests | [CauchyIndex](Separation/CauchyIndex.lean), [SignSampling](Separation/SignSampling.lean) and [Elimination](Separation/Elimination.lean) |
| A common finite Nash partition, including the upper envelope and active sets | [Nash](Separation/Nash.lean), [EnvelopePartition](Separation/EnvelopePartition.lean) and [ActivePartition](Separation/ActivePartition.lean) |
| Convergent Puiseux germs for both values from either side | [Puiseux](Separation/Puiseux.lean) and [ValuePuiseux](Separation/ValuePuiseux.lean) |
| Algebraic packing limit, partition for the value, one-sided limits and signed leading coefficients | [Transcendental](Separation/Transcendental.lean) and [AlgebraicLimits](Separation/AlgebraicLimits.lean) |
| Real quadratic zero count and the explicit bound for all local maxima | [Bezout](Separation/Bezout.lean) and [MaximaCount](Separation/MaximaCount.lean) |
| Stress supports and a finite list of critical levels | [Stress](Separation/Stress.lean) and [StressCount](Separation/StressCount.lean) |
| Free coordinates, dense relative balls and local dimension | [Interior](Separation/Interior.lean) and [ProjectionDimension](Separation/ProjectionDimension.lean) |
| Paths and the cokernel of inclusion on rational zero-dimensional homology | [LocalLength](Separation/LocalLength.lean), [SingularZero](Separation/SingularZero.lean) and [Homology](Separation/Homology.lean) |
| Jump-free range in all cube dimensions at least two | [Cube](Separation/Cube.lean) |
| Strict convexity of nonconstant smooth branches and the right linear term with quadratic error | [BranchShape](Separation/BranchShape.lean) and [RegularRight](Separation/RegularRight.lean) |
| Multiplier range and inequivalence at an upward change of slope | [Multipliers](Separation/Multipliers.lean) and [Coexistence](Separation/Coexistence.lean) |
| Analytic crossing parity, continuation and loss of rank | [Continuation](Separation/Continuation.lean) and [RankLoss](Separation/RankLoss.lean) |
| Explicit square growth constants and the three-site fourth root | [SquareGrowth](Separation/SquareGrowth.lean) and [Trapezoid](Separation/Trapezoid.lean) |
| All 17 transition charts, post-jump loss and depth transfer | [SquareRadicals](Separation/SquareRadicals.lean), [SquareReadout](Separation/SquareReadout.lean), [SquareLinear](Separation/SquareLinear.lean), [SquareDepth](Separation/SquareDepth.lean) |
| Twelve sites, all 11 cuts and every maximizing orbit | [TwelveClassification](Separation/TwelveClassification.lean), [TwelveAll](Separation/TwelveAll.lean), [TwelveCost](Separation/TwelveCost.lean) |
| Three solved coefficient programs | [WorkedJets](Separation/WorkedJets.lean) |
| Finite wall representation and every contact deletion of the extremal family | [PathWalls](Separation/PathWalls.lean) and [PathDepth](Separation/PathDepth.lean) |
| Limiting depth, optimal displacement scale and residual stress test | [Localization](Separation/Localization.lean) and [ResidualStress](Separation/ResidualStress.lean) |
| Sharpness from a weak local maximum | [Exclusion](Separation/Exclusion.lean) |
| Parallel deletion and the graph bound | [Deletion](Separation/Deletion.lean) |
| Maximum opening in ordinary spacing and locking | [OrdinaryOpening](Separation/OrdinaryOpening.lean) and [Geometry](Separation/Geometry.lean) |
| Located core and trace | [Trace](Separation/Trace.lean) |
| Global two-sided estimate | [Main](Separation/Main.lean) |
| Right limit, jump criterion and logarithmic order | [Limits](Separation/Limits.lean) |
| Jet extraction and recovery | [Jets](Separation/Jets.lean) and [Recovery](Separation/Recovery.lean) |
| Attained local and global right coefficients | [Coefficient](Separation/Coefficient.lean) |
| Left derivative, second coefficient and plateau | [LeftExpansion](Separation/LeftExpansion.lean) and [LeftPlateau](Separation/LeftPlateau.lean) |
| Collision endpoint and independent cluster minima | [ZeroExpansion](Separation/ZeroExpansion.lean) and [Clusters](Separation/Clusters.lean) |
| Global orbit in the path polytope | [GlobalFamily](Separation/GlobalFamily.lean) and [Dimension](Separation/Dimension.lean) |
| Full rank, finite maximizing sets, ordinary right expansion and complete family theorem | [EnvelopeFormula](Separation/EnvelopeFormula.lean) |

The two main statements are `Separation.Geometry.right_expansion` and `Separation.Path.all_depths`. The former includes the jump, the attained minimum over jets and the conversion to ordinary spacing. The latter takes the single assumption $d\ge 2$ and proves the global result on the full convex hull. The companion theorem `Separation.Path.realized_depth` starts from the same vertices and verifies every deletion round. The appendix explains the independent Lean proofs of the real algebraic steps, including convergence after an integer power substitution. The verification record gives the [hypotheses, proof boundaries and replay log](VERIFICATION.md#paper-ii).

The [proof index](papers/polytopes/AUDIT.md#numbered-results-in-sections-15) covers all 17 numbered results of Paper II. Run `python3 scripts/check_paper_ii.py` to compare the index with the manuscript, the declarations in `Audit.lean` and the archived replay records. This checks references. The Lean commands above check the proofs.

### Building the manuscripts

Run the following commands from the repository root using TeX Live with pdfLaTeX, XeLaTeX, Latin Modern, Noto Serif CJK SC, Noto Sans CJK SC, DejaVu Sans Mono, TikZ and the standard LaTeX packages. The [Paper III instructions](papers/jamming/README.md) also cover its BibTeX files and figure sources.

在仓库根目录运行下列命令。论文 IV 的两版各自含图。论文 V、VI 和 VII 的两个入口各与相应的正文源码放在同一目录。两份四次根札记共用图形源码，保留原中文 PDF 名称。编译文稿不会运行证明程序。

```bash
bash scripts/papers.sh
(
  set -e
  build_tex() {
    local engine="$1" src="$2"
    (
      cd "$(dirname "$src")"
      for pass in 1 2 3; do
        "$engine" -no-shell-escape -halt-on-error -interaction=nonstopmode "$(basename "$src")"
      done
    )
  }
  build_tex pdflatex papers/square/TwelveSites.tex
  for src in papers/square/{UnitSquareDistances-zh,OnlineResource1-zh,TwelveSites-zh,SquareJumps,SquareJumps-zh}.tex \
             papers/polytopes/SeparationPolytopes-zh.tex \
             papers/surface/paperIV{,-zh}.tex papers/jumps/paperV{,-zh}.tex \
             papers/paths/{paperVI,phase-rigidity}{,-zh}.tex \
             papers/turns/paperVII{,-zh}.tex; do
    build_tex xelatex "$src"
  done
  for stem in SquareFourthLean SquareFourthLean-en; do
    build_tex xelatex "papers/fourth-root/tex/$stem.tex"
    mv "papers/fourth-root/tex/$stem.pdf" "papers/fourth-root/$stem.pdf"
  done
  cd papers/jamming
  for stem in paperIII paperIII-zh; do
    xelatex -no-shell-escape -halt-on-error "$stem.tex"
    bibtex "$stem"
    xelatex -no-shell-escape -halt-on-error "$stem.tex"
    xelatex -no-shell-escape -halt-on-error "$stem.tex"
  done
)
```

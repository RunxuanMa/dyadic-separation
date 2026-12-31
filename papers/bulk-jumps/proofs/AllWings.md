# 任意点数第一深窗的两翼预算和大反力检验

[AllClean](AllClean.md) 的同点数比较足以把 [WingBudget](WingBudget.md) 的三次方预算传到每个点数。这里重做近孔标量比较，不需要在源端变动点数。新得的竖力检验仍有反力门槛，不能把多窗的总压下界当成上墙反力下界。

## 1. 起始构型

用 AllClean 的正孔紧带和记号。取 $m\to\infty,\ 0<c_0\le mg\le C_0$，$E$ 在第一深窗内，$X$ 为任意可行构型，假定某个固定 $0<\kappa<1/9$ 满足
$$
   \mathfrak l(E;X)=O(1),\qquad
   \mathfrak l(E;X)-\mathfrak l^+(E-m^{-\kappa})=o(1).             \tag{1}
$$
AllClean 定理 1 的 $s\le E\le t,\ \mathfrak l(E;X)=a+o(1)$ 以及该文定理 2 的所有近极小构型都有此性质。取子列固定极限 $mg\to G$，极限孔 $K$、支撑 $R=\max_K(|\xi|+|w|)$、高度 $D=\max_K|w|$，$\xi=x-1/2,\ w=(y-1/2)/\sqrt3$。按 [SameTransfer](SameTransfer.md) 任意固定孔外紧集有完整标号和 $O_{\rm loc}(g)$ 物理误差。位移除以 $g$ 后按 [BulkComparison §2](BulkComparison.md) 取局部强极限 $(\sqrt3 u,v)$。

**定理 1**　对 (1) 有 WingBudget (1)–(3)、(11) 的全部结论。特别是向内的竖移 $v_{\rm in}$、势损失 $J_0=\sqrt3|\partial_x V|\,|u|+|\partial_y V|v_{\rm in}$ 满足
$$
 \int_{\mathcal I}J_0+
 \int_{|w|<R}|\xi|\,|u|\le C D^3,\qquad
 \int_{|w|<R}|u|\le C D^2,                                       \tag{2}
$$
其中 $\mathcal I=\{|w|<R,|\xi|<R\}$，全按 $dx\,dw$ 在孔外积分。常数在取极限后对充分小的固定正孔一致。定理没有 $.51$ 的错配上限。

## 2. 目标网

取 $\kappa<\theta<1/9,\ \epsilon=m^{-\theta},\ \tau=r=\epsilon^2$，$R_m$ 为当前源支撑。由 (1) 有 $d\le C$，故 $d=o(\sqrt m\,\epsilon^{9/2})$。两半实排直接用 [ConeRepair §§2–4](ConeRepair.md) 及 [DeepRepair §§2–4](DeepRepair.md) 的 $r=\tau$ 情形。具体用 $A=R_m+10\tau$，第一轮实际末排在 $|w|=A+10\tau+o(\tau)$，第二轮再删 $o(m\tau)$ 排，所得实际末排记 $J_\pm$。仍有
$$
   s_{J_\pm}=o(\epsilon),\quad -o(1)\le V_{J_\pm}\le1+o(1),
   \quad V_{J_-}(x)+V_{J_+}(x')\le 1+\epsilon+o(\epsilon)
$$
（末式要求中线同侧且横距至多 $2A+\tau$）。$V_j$ 及 $s_j$ 为实际向内竖移及最大横移模，各已除以 $g$。这一步用 ConeRepair 引理 2 的**逐列**末排传递。

将两末排重置至 $|w|=R_m-2\tau+O(1/m)$，按 $F_n(1/m)$ 的目标标号选奇偶性，前缀仍为 $(46+o(1))m\tau$ 排。取 $\lambda=10^5\epsilon,\ \widehat\sigma=(1-3\lambda)\sigma$。两末排接入中带的向内竖移，包括预留量，写成 $L_\pm(x)$，除以 $g$ 后等于 $(1-\lambda)V_{J_\pm}(x)+o(1)$。更精确的接头预算用 ConeRepair §4，故可达的末排对有
$$
                        L_-(x)+L_+(x')\le g-\widehat\sigma .
$$
这里按 [RowRepair §5](RowRepair.md) 取半宽半高之和为 $R_m-\tau$ 的支撑矩形，暂删目标孔的内缩本，矩形及其 $c\tau$ 邻域包含在内，距孔外仍有 $c\tau$ 余量。目标孔支撑与 $R_m$ 只差 $O(m^{-3})$。由矩形障碍，每一贯穿有向路的端点均在中线同侧，横距至多 $2A+\tau$。

在每半分别取本侧所有可达来源的 $L_\pm$ 和 $-4g$ 的最大值为向内基准。近分界的一条斜步两端若均有来源，对应一条贯穿路，故两基准之和不超过 $g-\widehat\sigma$。有一端无来源时也成立。其余斜步用向内最大值不减。接头、横步及两侧压缩锥 $20gJ$ 全按 RowRepair §5，向上基准模至多 $6g$，故横步在扣宽处仍有至少 $8g$ 的竖差。新网位移 $O(g)$，在孔外向内至少还有 $cm\tau$ 的物理厚度，全有标号。外带复制、修正及删排不改变该处的极限场，用 SameTransfer §5 的基本胞单射平移论证即可。

取 $J_\pm$ 的实际列与向内高度的图集极限 $\mathscr T_\pm\subset[0,1]^2$。在 $\mathcal O=\{|w|<R,|\xi|>R\}$ 的内部，压缩锥为零，$w\ne0$ 时所有向外反走的路径均避开删点，故目标场几乎处处有横移零，向内高度为
$$
         v_f(x,w)=\max\{z:(x_0,z)\in\mathscr T_\pm,\
                                      |x-x_0|\le R-|w|\}.
$$
用 WingBudget §3 的奇偶、单调半径和 Fubini 论证。该网的能量 $(1-3\lambda)E>E-m^{-\kappa}$。因此 [MovingTest 定理 2](MovingTest.md) 在目标点数 $n$ 的上界也适用于 (1) 的右迹。原场的下界用 [FrontCost (3)](FrontCost.md) 取 $W_0$，正如 WingBudget §3。两端比较，消去共同外带，除以 $\sqrt3 G/\alpha$，即得
$$
 \int_{\mathcal I} J_0+
 \int_{\mathcal O}\big(\sqrt3|\partial_x V|\,|u|+
                    |\partial_y V|(v_{\rm in}-v_f)\big)\le C R^3. \tag{3}
$$
中部目标高度由绝对常数控制，梯度 $O(R)$，面积 $O(R^2)$。接回孔边的是真实参照最优者，不能改成只精确到 $O(n)$ 的选点公式。

## 3. 单列到极限场

另核对 (3) 后最敏感的单列比较。这里可利用完整外部。取 $0<\eta<(R-D)/10$ 固定。在 $R-4\eta<|w|<R+4\eta$ 选含两端长排的略大完整带，仍有固定孔余量。全部原点满足 $|U|+|V|\le C_\eta$，且 $\sum_j s_j\le C_\eta$。后式用外部平方和、[EvenRoutes (4)–(6)](EvenRoutes.md)，三个固定列的有符号高度增量在整个完整段内相消。这里包括构造目标时删去的排。

固定 $(x_0,z)\in\mathscr T_\pm$ 及趋近它的一列。从这列到向内时间在 $[.8\eta,1.2\eta]$、离该列横距至多 $\eta/40$ 的任意原标号，可以使用 ConeRepair 引理 2 的四段路线。确实排距 $d\asymp m\eta$，半步指标净差 $|z'|\le d/10$，$(d\pm z')/2$ 为整数，四段中后两段仍为正。起点在左半时先右走，前两段结束时不会越过左墙，总右步不超过 $.55d<m$，最后到给定点。右半反射。三个转排的单点概率均为 $O(1/d)$。沿一段用 $\Delta V\ge\mp\Delta U/\sqrt3-Cg|\Delta U|^2$，所以原终排 $j$ 有
$$
              V_j(x)\ge z-o(1)-C_\eta(s_j+d^{-1}+g).
$$
排平均令 $m\to\infty$，得 $v_{\rm in}\ge z$ 几乎处处成立于 $|x-x_0|<\eta/50,\ |\,|w|-R+\eta\,|<\eta/10$。这是对每一个指定来源的**邻域**结论，允许 $x_0$ 在墙上。

在左翼下半固定一个 Lebesgue 终点，距来源横距严格小于 $d_0=R-|w|$。令 $\eta$ 小于上述严格余量及 $d_0/4$。按 [ProjectedMass §1](ProjectedMass.md) 在可用的孔外带对极限场作小对称卷积，竖墙用奇偶反射。$w=-R+\eta$ 时起点横移为零，向内高度至少 $z$。到终点的所有反向路线保持距孔正余量，沿近墙水平段仍可用横移单调。故 WingBudget (4)–(5) 适用，总时间 $d_0-\eta$。先让卷积半径趋零，再让 $\eta\downarrow0$，取所有严格可达的来源，得 WingBudget (8)。适用的终点只需其自身为 Lebesgue 点，无需对不可数个来源取零测集的并。右侧及上半同理。该文 (9)–(10) 的积分吸收与 §5 的直接卷积给出全部结论。$\square$

## 4. 可传给哪些平衡

**推论 2**　再要求 $mg\le.51$。取靠近零充分小的固定正孔带。对 AllClean 定理 1 的每个足够大点数和每个这样的网格，有共同的 $z>0$，使在 $s<E<t,\ \mathfrak l(E)\le a+z$，任一闭值全局最优者上的下述各平衡均满足 [ForcedFlow (1)](ForcedFlow.md) 与 [RowRelay (2)](RowRelay.md)。

* 任一非零非负自应力。若真跳，每个闭值最优者都有这种力。
* 任一真实得分平衡，若原上墙反力 $B_y\ge m^{.165}$。

特别有
$$
     .60\,mB_y<B_x\le C mB_y,\qquad B_{\rm path}>.35\,mB_y .
                                                                    \tag{4}
$$
在 $4m^2-3k^2=1$ 时两个下界系数可用 $5.20,4.95$。对 AllClean 定理 2 的**精确**支撑点也成立。所以该文给出的斜率平衡只要存在，必有 $B_y<m^{.165}$。

**证明。** 沿违例子列令起始损失差趋零，支撑点用 AllClean (5)。有 (1)。能量趋于极限孔的 $\Theta(R)$，因为两种选点到 $e$ 的距离都趋零，且门槛幂次在 $(0,1/2)$，适用 [SlitTables 定理 1](SlitTables.md)。真跳时的择一及非零自应力 $B_y>0$ 用 [FirstClean 推论 2](FirstClean.md) 的证明。将力除以 $B_y$，得 $M=O(m^{-.165})$。逐项核对该推论以后的输入如下。

1. [TipBalance (1)](TipBalance.md) 由固定余量完整性得 $B_x=O(m)$。FirstClean (9) 只需固定孔外紧集上的同一完整性与 [ExcessChains](ExcessChains.md) 的荷载和角偏转估计。
2. [AllExterior](AllExterior.md) 在此基础上使用的起始得分比较即定理 1。[VirialRemainder](VirialRemainder.md) 的取截线及 ForcedFlow 引理 2 的斜切点比较只需上述完整性、归一后的体力界和有界亏损。于是同样有
$$
         1\le\tfrac12 G\bar E\lim (B_x+B_{\rm path})/m+
                                      2G/\sqrt3+C D
$$
（这里用归一化力）。接 ForcedFlow 推出 (4)，不需对任何其他点数的平衡求和。
3. [FlowTightness](FlowTightness.md) 和 [WallExcursion](WallExcursion.md) 中两翼所用的正是 (2) 和相同的完整性。接 [VerticalRelay](VerticalRelay.md)、RowRelay 的逐路证明，得到对每份竖力分解的同一选择。这里只使用闭值最优和已给的平衡，正则性在原文中用来产生平衡及事后积分。自应力与真实梯度两种情形的归一化误差已分别计入。

如不能统一选 $z$ 和路径质量常数，同时令其趋零、递增取网格便给出上述违例子列。最后精确斜率平衡的总墙力是 $O(m^{1+r_1})$，$r_1<1/9$。若 $B_y\ge m^{.165}$，与 (4) 矛盾。$\square$

**限制。** 这里不转用 ForcedFlow (2)–(3) 的小反力积分上界，那个上界用到比 AllClean 更窄的窗口。一般 $mg$ 下不能用 (4)，例如 $2G/\sqrt3$ 可以大于一。

# 第一深窗起始损失的整链流下界

把 [OpenRows](OpenRows.md) 的正增量排测试与 [FlatCuts](FlatCuts.md) 的短截力合并。这样可在 [FirstClean](FirstClean.md) 已强迫的压力范围内完整处理四个斜切点，包括单边荷载全都趋零、合计仍有正量的情况。对起始的一段固定正量损失，连续下降中受小整链流平衡支持的部分趋零。

## 1. 结论

取充分小的固定正孔面积紧带及 $0<c_0\le mg\le .51$。使用 FirstClean 定理 1 的
$$
       \nu=.165,\qquad .165<r_{\rm win}<\kappa<\gamma<1/6,
       \qquad n\in G_m,\quad u_n<s_n<t_n<v_n .
$$
$r_{\rm win}$ 即该文的 $r$。这里的 $G_m$ 占同一网格所给整数带的比例趋于一。$\mathfrak l_n(E)$ 是相对 $F_n(1/m)$ 的得分损失除以 $n$，$\mathfrak l_n(s_n)=a_n$。$B_x,B_y$ 分别为右墙、上墙反力，密墙定向为水平。$B_{\rm path}=\sum_P r_P$ 是 [IntegerPaths](IntegerPaths.md) 中所有 $m$ 步左右贯穿接触链的最小水平流之和，含墙端。用实际平衡，正则点的体力取 $\nabla_i S/n^2$，真跳点考虑无体力非负自应力。

**定理 1**　有固定 $z>0$，使对充分大的网格、所有 $n\in G_m$，在严格开子窗 $s_n<E<t_n$ 且 $\mathfrak l_n(E)\le a_n+z$ 时有以下结论。

1. 若在此真跳，则每个闭值全局最优者都存在非零非负自应力，每份此类自应力都有
$$
     .60\,m B_y<B_x\le C m B_y,\qquad
                       B_{\rm path}>.35\,m B_y,\qquad B_y>0 .     \tag{1}
$$
2. 在正则点上，每个闭值全局最优者的每份真实得分平衡只要 $B_y\ge m^{.165}$ 就有 (1)。若某一份不满足 (1)，则这类正则点归一化连续损失之和至多为
$$
                  C m^{-(r_{\rm win}-.165)/2} .                   \tag{2}
$$
这里和第 1 项都允许每种合格的密墙定向。如果 $4m^2-3k^2=1$，(1) 两个严格下界的系数可同时改成 $5.20,4.95$。

等价地，取起始的 $z$ 个单位，即将 $\mathfrak l_n$ 截在 $a_n+z$，则
$$
 z=\underbrace{\sum_{s_n<E<t_n}
       \left[\min(a_n+z,\mathfrak l_n^+(E))
                  -\min(a_n+z,\mathfrak l_n(E))\right]}_{H_z}
       + C_{\rm large}+O(m^{-(r_{\rm win}-.165)/2}).              \tag{3}
$$
$C_{\rm large}$ 是这段内正则点满足 $p=-t F'_n(t)/n^2>m^{1+.165}$ 且每一份平衡都有 $B_y>m^{.165}$ 和 (1) 的 $-F'_n(t)\,dt/n$ 积分。余项非负。若开窗无跳，$C_{\rm large}=z-o(1)$。这一选择可用半代数集合表述，或用有限个正则子弧分解。$H_z$ 只计实际跨过的得分，既不含 $u_n,v_n$，也不含 $s_n,t_n$ 上的跳幅。

### 斜切点估计

**引理 2**　[ObliqueWork 定理 1](ObliqueWork.md) 的两侧截断传力比较在 $Y=1,\ M\le C m^{-.165}$ 下仍成立。这里保留该文全部其他假设，包括 $d$ 有界、位移 $u$ 按物理单位计及左右截线同用每条边的左端点。即对每个固定充分小的 $a_*>0$ 可取两个侧口使
$$
           \mathcal L(x_+;I)-\mathcal L(x_-;I)\le C m^{-\epsilon_0}
                                                                   \tag{4}
$$
对任意非减一 Lipschitz 的 $T:\mathbb R\to[-1,1]$ 同时成立，$\epsilon_0>0$ 固定。各线的其余质量及保留比例要求不变。

**引理推出定理。** 先考虑 $\mathfrak l_n(E)-a_n\to0$ 的任意反例序列，包含任一选择的最优者、定向及平衡。在第 1 项的真跳点由 [FirstClean 推论 2 的证明](FirstClean.md) 有非负自应力，且非零自应力有 $B_y>0$。两类平衡都除以 $B_y$，则体力系数为零或至多 $m^{-.165}$，$Y=1+O(m^{-.165})$，并满足 [AllExterior §1](AllExterior.md) 的条件。上界来自 [TipBalance (1)](TipBalance.md)。局部处理时可再除以 $Y$ 使用 (4)。

若格孔紧带靠零充分近，能量都落在 $[1.28,1.31]$，由 [WindowSum](WindowSum.md) 和 [NineBands](NineBands.md)。取子列固定 $G=\lim mg,\ \bar E=\lim E$ 和当前孔的极限，令 $D$ 为该孔在 $w$ 坐标中的半高。按 ObliqueWork 推论 2 的证明，在外侧两口 $u/g$ 有统一界，取固定截断恢复线性函数，由 (4) 得 [GrazingPorts (1)](GrazingPorts.md) 在斜切点的上极限非正。此处只能对固定外部紧集恢复线性。其余各段及截口全部照 [VirialRemainder §§2–3](VirialRemainder.md)，遂有
$$
    1\le\frac{\bar E G}{2}\lim\frac{B_x+B_{\rm path}}m
                            +\frac{2G}{\sqrt3}+C D
$$
（$B_y=1$）。用 $B_{\rm path}\le B_x\le B_{\rm path}+m/2+o(m)$ 即得该文 (3)，在充分小正孔紧带下有严格余量。反例序列不存在。于是可取**固定** $z\in(0,1)$，否则对 $z=1/j$ 递增取网格及反例会得到刚排除的序列。上界中的 $C$ 可先按 TipBalance 的固定 $h_*$ 及 FirstClean 的 $z_{h_*}$ 选定。

剩下任一份平衡违背 (1) 的正则点必有一份 $B_y<m^{.165}$。即便加入所有 $p\le m^{1+.165}$ 的点和所有存在 $B_y\le m^{.165}$ 的点，也有 FirstClean (2) 的连续损失估计。最后按该文 §3 取截断函数的精确开区间分解，得 (2)–(3)。$\square$

## 2. 按矩形分配平方差

在 (4) 的证明中，高度按单位方形取 $r\ge m^{-.335}$，每个小矩形的物理宽度可比于 $U=mr$。先记录 [MovingDisks (1)–(4)](MovingDisks.md) 的局部版本。取一族小矩形，含工作加宽后均在距孔至少 $c r$ 处，直径至多 $C U$，中心分布在固定条数的直线上或它们的 $C U$ 邻域。任一半径 $U$ 球只遇固定个数的中心。对同一套例外盘和完整标号，有
$$
 \begin{gathered}
       \sum_i B_i\le C(m^{.001}/r+\#\{i\}),\qquad
       A\le C/(m r^2),\qquad \sum_i V_{1,i}\le C L/r,\\
       Q_i\le C\,d_i^2/(m r^3),\qquad
       d_i\ge r^2,\qquad \sum_i d_i\le C L                         \tag{5}
 \end{gathered}
$$
但最后一行的和使用 $\#\{i\}\le C/\sqrt r$。$L=\log(2m)$，$A,B_i,V_{1,i},Q_i$ 分别是位移上界、盘半径和（至少一）、格邻位移差的绝对值和与平方和。

为证第二行，取 MovingDisks §2 略小余量的误差测度 $\mu$，$\|\mu\|\le C/r$，$z_i$ 为小矩形中心。取足够大固定 $C'$，置
$$
          d_i=r^2+r\sum_{s=1,2,4,\ldots}^{s\le C m}
             \min(1,U/s)\,\mu(B(z_i,C'(U+s))).
$$
每一尺度每点至多遇 $C(1+s/U)$ 个球，故有上述总和。即使把各工作区再扩大一固定倍的 $U$，只对所需余量和初始标号求和，按 MovingDisks (2)，有
$$
                   \sum|\Delta(u,v)|\le C d_i/r,\qquad
                   \sum|(u,v)|\le C U d_i/r .                     \tag{6}
$$
每份质量在尺度 $s$ 分别乘以 $C\min(s^2,U^2)/s^2$、$C\min(s^2,U^2)/s$，外框项由 $r^2$ 吸收。第二式是末次转向的终点估计。沿 MovingDisks §3 的同一组删除，把树的末级长度取 $c' U$，$c'$ 充分小，在每轮收回一个缓冲。树的层数及重复轮数固定，每个起点在该矩形的测试都只用 (6) 的扩大区。终点单点概率 $O(U^{-2})$，故每轮新上界为
$$
                     C\left(\frac{d_i}{r U}+m^{-\kappa'/2}A_0\right),
$$
$\kappa'$ 为该文初筛指数，$A_0$ 取本轮前当前扩大区的上界。盘的筛选阈值完全不依赖 $d_i$，路径上平方差用 $C A_0$ 乘初筛绝对差，和该文相同。重复 $\lceil2/\kappa'\rceil+1$ 轮，余项由 $d_i/(r U)\ge1/m$ 吸收。得到当前矩形处位移界 $C d_i/(m r^2)$。乘 (6) 第一式得 (5)。这里只需内点版本。第一行由 MovingDisks 和有界重叠直接得到，盘半径和 $o(U)$。

## 3. 证明引理 2

沿 ObliqueWork §§2–4 作套叠矩形，保持三段方向、水平边、竖切线及读数约定。改取最内级 $a_0$ 满足
$$
                m^{-.335}\le r_0=a_0^2<4m^{-.335}.
$$
其余各级 $r=a^2$。在 $r\le m^{-.001}$ 时 [NarrowStress (1)](NarrowStress.md) 给整条水平截力上界 $Z_a\le C m^{-.165}a^3$，可取其中幂次余量 $.0001$。其余各级 $Z_a\le C m^{-.165}$ 仍用固定块。故 ObliqueWork (5)–(6) 上下口的费用仍按幂趋零。水平截线避开所需的盘投影，总长 $O(m^{.001}/r)=o(U)$。最内级及其相邻端点的位移上界 $C/(m r_0^2)=o(1)$，且
$$
          \sum_{\rm core} l_e b_e^2\le C m r_0 Z_{a_0}
                        \le C m^{1-.165-5(.335)/2}=C m^{-.0025}.
$$
所以该文 §4 的整数步数论证仍适用。

在其余各级的三个接续段中，按该文 §3 切分成宽度可比于 $r$ 的小矩形，局部工作区横向预留 $30r$，高度方向加宽一百物理格。各级上下口高度常数可固定得充分小，使侧段整个高度满足 FlatCuts (1) 的下缘，排数亦满足 OpenRows 的要求。上段只有正高度。于是按 (5) 及 [FlatCuts (1)](FlatCuts.md)，全部小矩形有
$$
        Z_i\le Z^*= C m^{-.155} r^2 .
$$
这里已含局部体力 $O(M r^2)$。对 $r>m^{-.001}$ 直接用 $C m^{-.165}$ 也足够。各级选线时按 ObliqueWork 的交集办法同时满足相邻矩形要求，最外两侧另要求法向分力模和为 $o(1)$。同一截段出现两次时标号一致，截断量精确相消。

对每个小矩形用 [OpenRows (1)](OpenRows.md)，选择
$$
                    D=\lceil m^{.14}\rceil,\qquad H=g/r.
$$
两者均在许可区间。$D$ 只在这里表示选排长度。先不计 $L Q_i/(Dg)$ 项。其余项在同一级求和后由 (5) 及 $\sum_i Q_i\le C L/(m r^3)$ 得
$$
    C Z^*\left[
       D\left(\frac{m^{.001}}r+\frac L{r^2}\right)
        +\frac L{r^2}+\frac1{r^{3/2}}+\frac L{m r^4}
        \right]\le C L m^{-.014}.                                \tag{7}
$$
例如 $Q_i/H$ 之和至多 $C L/r^2$。未计项可独自取与 $U$ 的较小者，因为 $\min(U,x+y)\le x+\min(U,y)$。有两个上界
$$
 \begin{split}
    C Z^*\sum_i\min(U,L Q_i/(Dg))
        &\le C L^2 m^{-.295}/r,\\
        &\le C L^{3/2} m^{.275}r .                               \tag{8}
 \end{split}
$$
第二式用几何平均及 $\sum_i\sqrt{Q_i}\le C L/\sqrt{m r^3}$，这一步没有矩形个数的平方根。两式取几何平均，得 $C L^2 m^{-.010}$。因此每级的有符号截断量增加至多一个按幂趋零的量。按 ObliqueWork (10) 在 $O(L)$ 级求和即得 (4)。$\square$

## 4. 这个比较还允许什么

在 (3) 中即使 $H_z=0$，现有上界也仍允许 $C_{\rm large}=z$。下界针对完整贯穿链上的最小流，允许它们随间距改变、先后承压。对每个正则点，即使每个闭值最优者都有大整链流，仍不能把带体力的平衡改写成精确自应力。要强迫真跳，尚需限制这类正则点所能承担的得分损失或直接排除某些中间得分。

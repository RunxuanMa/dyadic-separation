# 第一深窗的小上墙反力排除

本证明使用 [TipRefill](TipRefill.md) 的实际得分比较及 [AnchoredDisks](AnchoredDisks.md) 的夹层内标号。结论适用于每一个合格网格。它排除 [NineGrids](NineGrids.md) 中一类承受高压的构型，尚未排除另一类。

## 1. 压力定理

采用 [EighthCut §1](EighthCut.md) 的条件。固定充分小正孔紧带，$mg$ 任意固定正紧带，$\ell=m-\sigma,\ \sigma\asymp m^{-2}$，真实闭值或右迹全局最优者，$d\le D_0$。密墙水平，允许任意满足这些条件的轴序。用实际非负平衡，不加等高力偶。写
$$
  M=m^2\max |f_i|,\quad F=\sum |f_i|,\quad X=B_x+F,\quad
           Y=B_y+F,\quad P_*=X/m^2,\quad L=\log(2m).
$$

**定理 1**　充分大时不存在满足
$$
       P_*>0,\qquad M\le m^{.889}P_*,\qquad
                      Y\le m^{.890} P_*                           \tag{1}
$$
的平衡。两项均允许任意固定倍数。特别地
$$
             B_x\le C(m^{1.111} M+m^{1.110}Y).                   \tag{2}
$$
若在第一深窗取 $p=-t F'_n(t)/n^2>m^{1+\nu}$，$.111<\nu<1/9$，则每个合格最优者的每个真实得分平衡均有 $B_y>m^{\nu-.110}$（充分大时）。因此 [NineGrids §3](NineGrids.md) 中取 $0<\omega\le\nu-.110$，所选的正则高压层**没有红色情形**。

最后一点使用 $M+F\le C,\ p=B_x+B_y-F_n(t)/n^2$。若有无穷多例外而 $B_y\le m^{\nu-.110}$，则 $P_*\gtrsim m^{-1+\nu}$，满足带固定倍数的 (1)，矛盾。注意 $F$ 只表示体力模和。无非零得分梯度的自应力也按定理假设另行适用。

## 2. 中间层的局部估计

反设 (1)。用 [ShallowPower 定理 1](ShallowPower.md) 及 [LowPower (1)–(2)](LowPower.md) 的 [TieredRefill](TieredRefill.md) 版本。由按高度配给且每个容量不超过 $(G_{\chi_b}^V)_+/(2\sigma)$，必有
$$
     \sum_{\rm middle}(G_{\chi_b}^{V})_+\ge c P_* .               \tag{3}
$$
这里仅取两端链都在同一尖一侧、参考高度超出孔尖 $m^{.556}$ 至 $C m^{.700}$ 的保留坏层。横截断 $\chi_b$ 用 [InsideCuts](InsideCuts.md) 的 $b\asymp m^{-.136}$。

按上述高度分二进组，跨界至多 $O(L)$ 对，每对两口的截断费用 $\le C H Z'$，其中
$$
      H=C m^{-4/7} L^{1/7},\qquad
                 Z'=C L m^{.508}P_* .                            \tag{4}
$$
这是 [InsideCuts (2)](InsideCuts.md) 的较大矩形截力界及 [ChainBlocks (6)](ChainBlocks.md)。$Z'$ 也含下文工作区体力，因 $M m^{-.136-.300}\le C m^{.453}P_*$。在每组记 $R=m^{1-v}$，$.300\le v\le.444$，允许固定倍数。每组保留坏层数 $N\le C L m^v$，按 [InnerGate (5)](InnerGate.md) 的证明，层的纵向加宽仍在离孔至少 $c R$ 处，以层高分组后重数有界，每个坏层的费用至少正常数。

把截断拆为有界个支撑在横宽 $O(U)$ 核心内的非负截断 $\phi$，$U=c_0mb\asymp m^{.864}$，按物理横坐标的斜率 $O(1/U)$，$c_0$ 取充分小使工作区落入 (4)。沿用 [ColumnCollapse](ColumnCollapse.md) 工作区、核心、缓冲，特别 $R=o(U)$。只需对任意所选坏层子族估计每块 $\sum G_\phi^V$，最后选取 (3) 的正项。每个组取从最下至最上端链间的**全部**带，按 [AnchoredDisks (1)–(2)](AnchoredDisks.md) 取盘。写
$$
 \epsilon=10^{-5},\quad B=1+\sum B_i\le C m^{v+\epsilon},\quad
    Q\le C H L^2 m^v,\quad T=BH+Q,\quad
                  D_{\rm load}=R Y+B^2 Z' .
$$

我们证明
$$
 \begin{split}
 \sum G_\phi^V\le{}&
   C\left[H(1+B^2/U)+B/m+\sum e_i\right] Z'\\
     &+ C\sqrt{\sigma D_{\rm load}
                  \big(T Z'+H^2 X/U\big)},                       \tag{5}
 \end{split}
$$
其中 $e_i$ 为 [AnchoredGaps](AnchoredGaps.md) 的锥内上端误差。这是 ColumnCollapse 的分带版本，**不使用** $B^2\le C R$。

### 2.1 水平平方功

在整个组的排号区间中，去掉碰到任一本带盘的本带排并加固定排数缓冲，再去掉首末排的固定缓冲。删排数至多 $C B$，留下的每个连续段有共同完整的真实匹配及位移界 $H$。相邻两带在共用端链上的标号一致，不再为每一条端链收一次代价。用 [MarkedWork §§2–4](MarkedWork.md) 在这些连续段上测试。仍有
$$
   \mathcal H=\sum_{\rm core,\ clean\ horizontal}l_e d_{e,y}^2
                     \le C (T Z'+H^2 X/U).                       \tag{6}
$$
事实上每段及其两端只需 $C(H+Q_{\rm seg})Z'$ 加 $C(H/U)^2$ 乘该段实际水平荷载之和。标记整排只用段内真实标号，体力加段端力按 (4) 计。各段 $Q_{\rm seg}$ 之和至多 $C Q$，实际横荷载在全段加总至多 $C U X$。删排上的干净横步仍在高 $2H$ 的带内，积分真实横截力每排至多 $2 H Z'$。端排即使位于盘中，也只在有实际分离和准确标号时计干净步。

### 2.2 水平荷载按排取最大

对所选每带只用开部内边及连接两端链的边，不含端链横步。对核心和定宽缓冲内干净水平接触，有
$$
          \sum_{\rm open\ rows}\max_{\rm row} l_e
                         \le C(RY+B^2 Z').                        \tag{7}
$$
重复 [BrokenPorts §3](BrokenPorts.md) 的分箱。先取一个共同竖切口，该口各带开部的横流至多 $C h_i Y$，由 [SignedPorts (5)](SignedPorts.md)，因没有介于这两条链间的其他最短贯穿链。用 $y=\alpha(j+1/2)+r$ 分箱（下尖相应平移），$|r|\le .1$。干净横步同箱，干净斜边按相邻排之间的截线及其竖向分量下界，全部荷载至多 $C R Z'$。各带涉及自身盘的边共 $O(\sum B_i^2)$ 条，因为定宽加大后点数由分离控制，含实际点或标号可能失配的边。每条 $l_e |d_{e,y}|\le Z'$，用任意横过该边内部的非顶点截线即可，水平时乘积为零。取 $r$ 均匀随机，跨箱概率至多 $C |d_{e,y}|$，故可选到跨箱坏边荷载至多 $C B^2 Z'$。沿每个箱用水平平衡，箱内边横流随横坐标的总变差由跨箱荷载、两端口荷载和体力控制。口边也可直接由每带 $C Z'$ 控制。注意这里干净斜边和体力的实际界可用 $Y$（全宽竖力至多 $Y$，体力模和至多 $Y$），不必假设所写的上界 $Z'\le Y$。从共同竖口出发各箱取最大，干净水平步 $|d_{e,x}|\ge1/2$，得 (7)。

### 2.3 压缩横坐标

每带独立用 [ColumnCollapse (3)](ColumnCollapse.md) 的 $W$。仅压缩本带 $B_i$ 的定宽横投影，坏边上的两端最近横标号在同一压缩区间。半径用 $(j-p)/2+C_1 B_i$，上端费用至多 $e_i+C\sqrt{\sigma B_i}$。向上步按最近排号取整后排号不减，干净斜步中心横距至多 $1/2$，任何涉及坏点的步都把中心固定，故这些步上 $W$ 的变化不产生正功。横向截断变化按斜边、坏边的上述数目和竖分力分别计 $C(R+B^2)H Z'/U$。体力项至多 $C H Z'$。

每个开排的干净水平步上 $\sum|\Delta(\phi W)|^2\le C\sigma$，因为非降压缩映射保持各步区间内部不交，滑动最大值导数平方积分至多为母链两倍，$H^2=o(U\sigma)$。故实际竖向平衡的横步费用由 (6),(7) 及 Cauchy 给出 (5) 的根号项。$B_i\ge1$ 或为零，$\sum\sqrt{B_i}\le B$。合计即证 (5)。此处坏区内取整只用于给顶点赋测试值，没有赋予它虚构的格邻分离条件。

## 3. 排除

由 [AnchoredGaps (1)](AnchoredGaps.md)，$\sum e_i=O(m^{-.511})$。去掉固定次对数，(5) 非根号项除以 $P_*$ 的各个指数至多
$$
       .508-4/7,\quad .508-4/7+2(v+\epsilon)-.864,\quad
          .508+v+\epsilon-1,\quad .508-.511 .
$$
根号项除以 $P_*$ **再平方**，指数至多
$$
 -2+\max(1-v+.890,\,2(v+\epsilon)+.508)
         +\max(v+\epsilon-4/7+.508,\,2-8/7-.864).
$$
全区间上非根号项不超过 $-.003$，平方后的根号项也有固定负余量。故每块对任意子族都有 $\sum G_\phi^V\le C m^{-.002}P_*$。加回跨组的 $O(L)$ 对，连同所有组求和为 $o(P_*)$，与 (3) 矛盾。$\square$

**范围。** 现在首个损失单位的无跳假设需要大上墙反力在多窗同时出现。不同最优者没有共享墙力上界，(2) 中的 $Y$ 项不能直接省略。

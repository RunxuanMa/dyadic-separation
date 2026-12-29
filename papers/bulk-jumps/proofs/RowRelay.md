# 第一深窗中跨排增高或贯穿链荷载集中

[PairRelay](PairRelay.md) 允许同一条贯穿链上的三步或更多步共同传力。这里对同一排上的增高不计次数，允许将**整排**都扣除。代价是保留一种可以用有限点数直接检查的荷载集中情形。证明对真实得分平衡也成立，不要求 [RankVariation](RankVariation.md) 的孔边延拓费用趋零。

## 1. 开窗内的结论

取 $0<c_0\le mg\le .51$，用 [VerticalRelay §1](VerticalRelay.md) 的 $G_m,\nu=.165,r_{\rm win},s_n,t_n,a_n,\mathfrak l_n$ 和竖力路径测度 $\mathfrak p,\mathfrak p_0$。仍以 $B_y$ 归一化为一，$r_P$ 是 $m$ 步左右贯穿接触链 $P$ 的最小水平流，含墙端。$\mathcal E$ 包括这些贯穿链上的步以及 $|\xi_e|>R_m+3D_m/2,\ |d_{e,x}|>.9$ 的远翼接触。令 $j(e)$ 为实际物理中点纵坐标除以 $\alpha$ 的最近整数，恰在中间取较小者。写
$$
 \begin{split}
    L_{\rm row}(\pi)
       &=\sum_{e\in\pi\cap\mathcal E}h_e-
                   \max_j\sum_{e\in\pi\cap\mathcal E:\ j(e)=j}h_e,
                      \qquad h_e=|d_{e,y}|/g,\\
    \mathcal A_W&=g\sum_P(r_P-W)_+ .
 \end{split}                                                        \tag{1}
$$
空路两和为零。$W=5$，在 $4m^2-3k^2=1$ 上可改为 $W=128$。

**定理 1**　正孔面积紧带充分靠近零。存在固定 $c,z>0$，对所有充分大网格，所有 $n\in G_m$，在
$$
                 s_n<E<t_n,\qquad \mathfrak l_n(E)\le a_n+z
$$
取任一闭约束全局最优者及合格密墙定向。考察其任一非零非负自应力，或正则点上任一归一前 $B_y\ge m^{.165}$ 的真实得分平衡。对实际竖力的任一分解，以下两项至少有一项成立：
$$
    \boxed{\qquad \mathfrak p_0\{\pi:L_{\rm row}(\pi)\ge10^{-6}\}
           \ \ge c
       \qquad\text{或}\qquad
              \mathcal A_W\ \ge .0005 .\qquad}                     \tag{2}
$$
第二项要求超过 $W$ 的荷载合计至少为 $.0005/g$，不是只要一条稍重的边。第一项要求正量底顶路径在不同排传力，所经过的排可以包括断开的远翼排。排间距允许小到一格。

在开子窗的前 $z$ 个归一化损失单位内，正则点中只要有一份最优者、平衡和分解能同时避开两项，该部分连续损失合计至多为
$$
                        O(m^{-(r_{\rm win}-.165)/2}).
$$
此处把所有有小上墙力的点也算入。有真跳时每个最优者都有自应力。仍按 [ForcedFlow (3)](ForcedFlow.md) 的开窗恒等式使用这些结论。没有把 $s_n,t_n$ 处的跳幅包括进来。

## 2. 整链中可使用排时钟的部分

以下先按 [FlowTightness §1](FlowTightness.md) 取序列，起始损失与 $a_n$ 相差 $o(1)$。固定正孔极限 $D,R$，$mg\to G\le.51,\ E\to E_0\in[1.29130,1.29600]$，见 [WallExcursion §1](WallExcursion.md)。所有力用归一后的值，$B_y=1$，$F=\sum |f_i|=o(1)$。记贯穿链全集为 $\mathcal P$。由 [ChainRanges 引理 1](ChainRanges.md)，其各自的步都在一个排号 $j_P$ 上，同一路经过该链的步在一个单调段内。这里只用引理 1 的分离几何，**不用**该文定理 2 的端点假设。

还须核对从排号到物理链。左墙端在完整格区，$j_P$ 确定，标号横坐标为零。同排奇偶性使它是长排。不同整链的左墙端相距至少一，不能使用同一排号。因沿整链物理高度摆幅为 $o(1)$，所有步的 $j(e)$ 正是 $j_P$。其每步横投影至少 $1-\sigma$，到第 $i$ 步后横坐标与 $i$ 相差至多 $\sigma$。所以只要这个排号在远翼上出现，位于相应一翼并有一固定宽度缓冲的各整链点都用该长排的整数列。远翼在固定孔外紧集，匹配误差物理量为 $O_D(g)$，每个标号唯一，横接触只能是相邻整数列。故 $\mathcal E$ 中不在整链上的步，不能与某一条整链同排号。

**引理 2**　有 $\mathcal P_1\subset\mathcal P$，使其余的链数至多 $C Dm+o(m)$，$C$ 对小孔一致。在 $\mathcal P_1$ 上可以用 [RunClocks](RunClocks.md) 的权重 (4)。若
$$
       Q_P=\sum_{e\in P}h_e w_e-\sum_{e\in P}h_e^2,
            \qquad d_P=(\delta-Q_P)_+ ,
$$
则对该文任一组 $\lambda,\delta$ 有
$$
 \begin{gathered}
      Q_P\ge-o(1),\qquad d_P\le\delta+o(1),\\
      \frac1m\sum_{P\in\mathcal P_1}d_P
                  \le \frac{A}{\lambda}+C D+o(1),
                       \qquad A=.004857.                          \tag{3}
 \end{gathered}
$$

**证明。** 在 [BridgeGrid 引理 2](BridgeGrid.md) 取固定裁边时间 $D/100$（必要时取更小的绝对常数倍），得两张向内高度表。可在 $D\to0$ 前固定每个孔再选时间，所需仅为时间不大于 $D/100$。其排数和 $N$ 有 $N/m\ge 2T-O(D)$，其中 $2T=1/\sqrt3$。误差允许依赖固定正孔。两张表都取实际长排中的子列，各表值与相应向内高度一致相差 $o(1)$，表能量至少 $E_0-o(1)>33057/25600$。

两表合并时将上表的数改成一减原值，顺序反转。仍为排时钟表。事实上两端末排同列相加至多 $1+o(1)$，由 [SlitTables (7)](SlitTables.md)。需要跨缝相邻列时，同一条 (7) 也适用，因为其同侧条件有固定正的中心余量。若要消去 $o(1)$，先把两张向内表同乘 $1-o(1)$ 再翻转。所得整表在上半与实际向上高度还差 $O(\sigma/g)=o(1)$。这里的 (7) 取的是表抽取及交接域比较后的不等式，未加前缀或插入新排。可减小上述固定裁边时间，给接头的插值网留出余量。

令 $\mathcal P_1$ 取表中出现的整链。实际整链步的 $h_e$ 是同排相邻列的物理高度差模除以 $g$。全部长排数至多 $k/2+1=2Tm+O(1)$，故所余整链数满足要求。由 VerticalRelay §3，实际每条整链有 $\sum h_e^2=E+O(g^2)$。取此实际排使用 RunClocks 定理 2，给每条选中链 $C_j\ge p_0+\lambda d_P-o(1)$，其余表排用该文 (2)。$Q_P\ge-o(1)$ 由实际单调段总幅至多 $1+o(1)$，误差均一致。因 $C_j$ 总和至多 $m$，且 $1-p_0/\sqrt3<A$，得 (3)。$\square$

## 3. 逐排计入实际竖力

对 $\mathcal P_1$ 用上述权重。对其余整链上的全部步取权重零，包括在远翼内部的部分。对 $\mathcal E$ 中不在整链上的步，使用全局向上坐标 $v=(X_y-\alpha j)/g$，两端都在 $[-.25,1.25]$ 时取 $w_e=.6h_e$，否则取零。一路的读数为
$$
                  N(\pi)=\sum_{e\in\pi\cap\mathcal E} w_e .
$$
同排号经过的步合计权重至多一。对整链用单调段的权重界。对非整链，沿实际竖力路径物理高度严格增加，同排 $v$ 的开增高区间两两不交，故所计 $h$ 之和至多 $1.5$。此处不要求一路在两翼间的部分有标号。逐步 $w_e\le100h_e$，所以
$$
                     N(\pi)\le1+100 L_{\rm row}(\pi).             \tag{4}
$$

在远翼的非整链步上有
$$
                  \sum_{w_e=0}g l_e h_e^2=o(1).                 \tag{5}
$$
这是 [VerticalRelay (5)](VerticalRelay.md) 的同一端点比较，记录论证以免由步长直接推断端值。极限测度由 $g|\Delta v|^2$ 的极限乘以固定常数控制，因为非整链荷载有 [FirstClean (9)](FirstClean.md) 的逐步界。用 [ProjectedMass §3](ProjectedMass.md) 的逐点界，在 $D<|w|<T$ 内部所有端点值在 $[0,1]$ 到 $o(1)$。两竖墙在这些高度用该文的逐列估计，水平墙上至多可数个例外位置。单个位置无质量，由该文 (10)。在 $|w|<D$ 的每个紧子带，按 [WingPackets (2)](WingPackets.md) 只有至多可数条水平线可承载非零的极限。具体地，先只计排最大荷载至少 $\eta$ 的部分，费用以外的误差至多 $C\eta$，再取 $\eta\downarrow0$。每条线及另外两条 $|w|=D$ 的线，ProjectedMass §3 的直线比较均给除可数个位置外所有趋近的端点值有 $0\le v\pm u\le1$ 到 $o(1)$。两翼取 $|\xi|>R+D$ 的缓冲。故 (5) 成立。

记 $\rho_1=g\sum_{P\in\mathcal P_1}r_P,\ \rho=g\sum_{P\in\mathcal P}r_P$。用 [VerticalRelay §3](VerticalRelay.md) 的 $W_{\rm out}$，仍扣掉全部整链最小流。计入 $\int N\,d\mathfrak p$ 的边流量为 $g l_e h_e$。对 $\mathcal P_1$ 每一步分出最小流所用的 $g r_P h_e/|d_{e,x}|$，余力及其他各步只在远翼记入下界。则
$$
 \int N\,d\mathfrak p\ \ge\
     \sum_{P\in\mathcal P_1}g r_P(E+\delta-d_P)
                    +1.20 W_{\rm out}-CD-o(1).                   \tag{6}
$$
确实，整链项用 $|d_{e,x}|\le1$ 以及 $\rho=O(1)$。余力项在远翼为 $g\widehat l_e h_e$ 乘相应权重，那里 $|\Delta W_e|^2=h_e^2(1+O_D(g^2))$，$\Delta W_e$ 沿用 VerticalRelay 中的位移差记号。除 (5) 以外，需要扣掉未选整链的远翼余力功，其每链至多 $Cg$，用逐边余力界和该链的平方和。故合计至多 $CD+o(1)$，其余使用 $w_e\ge(.6-o(1))h_e$ 以及有界余功。没有重复计入最小流。

## 4. 不同排间的传力

取 RunClocks (5) 的参数表，第一组用于 $W=5$，第二组用于 $W=128$。置 $B=1+\delta/E$。$B<1.20$。由 (3)，
$$
 \begin{split}
     g\sum_{\mathcal P_1} r_P d_P
          &\le (mg) W A/\lambda + CD+o(1)
                         + \delta g\sum_{\mathcal P_1}(r_P-W)_+,\\
     (E+\delta)(\rho-\rho_1)
          &\le CD+o(1)+(E+\delta) g\sum_{\mathcal P\setminus\mathcal P_1}
                                                     (r_P-W)_+ .
 \end{split}
$$
其中使用 $g\#(\mathcal P\setminus\mathcal P_1)\le CD+o(1)$，$W$ 为固定常数。将两式代入 (6)，再用 VerticalRelay (3) 的一单位竖功下界，得
$$
 \int N\,d\mathfrak p\ge
  B(1-EG/6)-(mg)WA/\lambda-(E+\delta)\mathcal A_W-CD-o(1).         \tag{7}
$$
这一步保留了未选排的全部超额荷载，允许最小流集中在一条排上。$C$ 对小孔一致。

反设 (2) 两项同时失效，取子列使左项路径质量趋零且 $\mathcal A_W<.0005$。在 (7) 的下界中使用最大的 $E_0=1.296$，以及 $G\le.51$ 或第二组的 $G=1/8$。由 [有理检验](../certificates/run_clocks.py) 有
$$
             \liminf\int N\,d\mathfrak p>1.0008-CD.               \tag{8}
$$
另一方面将第一项所计底顶路径及所有涉及体力端点的路标出，标出质量趋零。由 [FlowTightness (1)](FlowTightness.md)、$w_e\le100h_e$ 和 (4)，
$$
             \limsup\int N\,d\mathfrak p\le1.0001+C'\sqrt D .     \tag{9}
$$
这里有权重的整链都在 $|w|\ge R$ 的完整带，留有离孔的固定余量。非整链只计远翼，$\mathfrak p$ 总质量为 $1+o(1)$。对先取的足够小固定正孔，(8) 与 (9) 矛盾。

若定理没有共同 $z,c$，令它们一起趋零，递增取违反者及一份分解，并取固定正孔极限、固定参数组及平衡类型，即回到刚排除的序列。正则点的连续损失结论用 [FirstClean (2)](FirstClean.md) 的小上墙力集合覆盖，真跳时的自应力存在性用该文推论 2。$\square$

**范围。** (2) 同时适用于带真实体力和无体力的情况。它未排除由持续满足其中一项的正则点承担全部损失。重载情形可另用 [PairRelay](PairRelay.md) 检验同排两步后的增高，但那里的真实得分平衡有额外的延拓选项。

# 从远侧墙到整面墙，显式保留孔尖最短链项

在 $M=o((m\log m\log\log m)^{-1/2})$ 时，[FixedTips](FixedTips.md) 直接给出下文所需的 $X=O(m)$ 和 $\mathcal T=0$。对更小的体力，见 [ExitMark](ExitMark.md)。

副分支 [NormWork](../bulk-jumps/proofs/NormWork.md) 估计的是 $B_{\rm far}$。整面竖墙还要计入两条过渡高度处的集中反力。本篇给出一个分解。只把实际**最短贯穿链**在两个孔尖的代价留在式中，不需要整个孔尖邻域的每一条边都有公共标号。

## 1. 设定和结论

按 [FrontLoad](FrontLoad.md) 与 [SeventhCore](SeventhCore.md)，包括 $X=o(m^2), B_y=1, F=o(1)$，取闭值最优、无额外力偶的第一重序列。使用 [NormWork §1](../bulk-jumps/proofs/NormWork.md) 的窗口、首段 $o(1)$ 损失或同类支撑点条件，以及该文对完整带的输入。$E\to\Theta(R)$，$\sigma=Eg^2/2$，$mg\to G\in(0,\infty)$。两半均朝孔读高度和竖力。上、下两半高值侧在相反的物理方向。取 $R=R_7$ 或按第一重极限之后再令 $R\to R_7$。在 $R=R_7$ 情形删去外层极限。对以下有限个量取共同子列，先固定实现所要估计的上极限的序列。

在每个交点，$b,h$ 见 [FrontBudget §1](FrontBudget.md)。将交点的最终竖力原子记为 $L_i$，位置在 $|\xi|=R_7-D_7,\ |w|=D_7$。定义
$$
          L_h=\sum_{i=1}^4 h_i L_i
                   \le c+(1+c)=1+2c .
$$
两截面的高侧总竖力为一，低侧总竖力也为一，见下文。定义一个有物理含义的余项。给每条恰有 $m$ 条单位接触的左右贯穿链 $P$ 取 [WallIntervals](WallIntervals.md) 的最小水平分力 $r_P$。$a_e>0,b_e$ 是链上步的水平、竖直分量，$\xi_e,w_e$ 按中点。
$$
 \mathcal T=
 \lim_{\rho\downarrow0}\limsup_{R\to R_7}\limsup_m
 \frac1g\sum_P r_P\!
   \sum_{\substack{e\in P,\ |\xi_e|\le\rho\\
                ||w_e|-D|\le\rho}}\frac{b_e^2}{a_e} .
                                                                    \tag{1}
$$
下列式子在 $\mathcal T$ 有限时给出上界；若无此先验，可直接使用 §3 逐链扣除所列部分的形式，避免无穷量相减。

**定理 1。** 存在与 $G$ 无关的固定 $C$，使得
$$
 \boxed{\quad
     1\le\liminf E g B_x\le\limsup E g B_x
                       \le 2+(2+C)L_h+\mathcal T .
       \quad}                                                       \tag{2}
$$
下限和上限在同一取极限方案中读。若只在某条子列取到 $L_i$，就只对该子列用右端。若 $R=R_7$ 或第二重极限中 $G$ 有界，则有更精确的
$$
 \boxed{\quad
       \limsup E g B_x\le 2+2L_h+\mathcal T
                          \le 4(1+c)+\mathcal T .
       \quad}                                                       \tag{3}
$$
这些式子对任一竖墙相同。若四个界点都没有竖力原子，右端降到 $2+\mathcal T$，不要求 $G$ 有共同上界。

## 2. 完整排一直读到过渡高度

每半在 $d=|w|>D$ 取长排，切到随后一隙，所选切口从实墙方向逼近 $D$。以下每个切口先固定与 $D$ 的正距离，在第一重序列中选取，再让这一正距离趋零。可以选择得相邻两排横移最大模均为 $o(1)$，且避开必要的不可切高度。具体是按 [OuterShare §2](../bulk-jumps/proofs/OuterShare.md) 和 [ForwardWork (3)](../bulk-jumps/proofs/ForwardWork.md) 选排，使用任一稍大、离 $D$ 有正余量的完整带。可令上、下两切口趋到相同的 $d$。取慢对角序列，$d_m-D\to0$，并使每次固定余量下需要的估计都达到所选精度。记两条外部完整带共计的同一侧竖墙力为 $B_{\rm out}$。由 OuterShare (2)，
$$
       E g B_{\rm out}+H_{\rm out}
                   =2(A_-+A_+)+o(1),\qquad H_{\rm out}\ge0 .       \tag{4}
$$
$A_\pm$ 是相应口的实际竖分力乘带内端点高度之和。可改读穿口接触的另一端，因两排横移均小，接触投影恒等式给 $|\Delta V|\le C|\Delta U|+O_{\rm loc}(g)$；对角过程中先固定高度再控制误差。横移参考墙的选择只产生 $O(g)$ 修正，两半可以按各自方向读。式 (4) 也可用 [PairedRows §2](../bulk-jumps/proofs/PairedRows.md) 的同一测试直接得到。

两截面上分布有统一的下列性质。

* 总竖力各为 $1+o(1)$。按 [VerticalCone (2)](../bulk-jumps/proofs/VerticalCone.md)，极限支撑在 $|\xi|\ge R-D$。两半在同一物理半侧的竖力份额相同，沿用 OuterShare §3 的横向测试即可。其测试变化区在 $|\xi|<.0003$，对一切靠近 $D$ 的切口都在空菱形内。该文对开带中间和两端条带的估计在缩短高度区间后仍成立。故两高侧总量为一。
* 必须避免在端口附近用无界的高度乘趋零的竖力。处理方法是对每一个固定 $d>D$ 先在 $|\xi|\le(R-D)/3$ 上使用该处的完整带局部位移界和竖力趋零，选好误差后才让 $d$ 下降。其余点都在统一孔外区域，按 FrontBudget (1) 与常值区的比较有一致界。近墙按 ThinLayer §4 的单侧比较，真实格位也适用。
* 放到最终两重极限，严格在界外的高度值为本侧的 $b$，因为在离交点固定正距处可用 [SeventhCore §3](SeventhCore.md) 的常值比较。先留固定余量再缩小。界点处的超出量在 $[0,h]$ 内，用 FrontBudget (1)。在该邻域的排隙截力是开带端迹，由 FrontLoad §2。

于是若把四口的 $V-b$ 加权原子之和记为 $D_{\rm in}^{\rm tot}$，用共同子列有
$$
               A_-+A_+\longrightarrow 1+D_{\rm in}^{\rm tot},
       \qquad 0\le D_{\rm in}^{\rm tot}\le L_h .                   \tag{5}
$$
这一步不要求 $G$ 有共同上界。带内外口的基准一致，在四个交点处既可使用来自完整排的位移，也可用下游薄层首排的位移。

## 3. 余下墙力和逐链计费

在每个第一重极限中，开带 $|w|<D$ 的任一内闭子带，竖墙力有局部界。可用 [WingPackets §1](../bulk-jumps/proofs/WingPackets.md) 开头的水平平衡：在两道有正缓冲的排隙之间，从墙求和到一条在孔内的竖缝。孔内有无点的固定宽缝，排隙口可平均选到总荷载有界，或直接用两道横截面上的竖力和该处的局部迹界。这是 [VerticalCone §3](../bulk-jumps/proofs/VerticalCone.md) 的局部化，不使用 WingPackets 后文的小错配假设。因此乘 $g$ 后为零。缓慢耗尽，可将外部带以外尚待计的墙力全部归至两段宽度 $o(m)$ 的高度区间，加上乘 $g$ 后为 $o(1)$ 的误差。内边界可选择得比 §2 的外边界更慢趋到过渡点。

对这两段用 WallIntervals (1)，除去最短贯穿链的最小力，余量为 $o(m)$，故
$$
         E g(B_x-B_{\rm out})\le E g\sum_{P\in\mathcal C} r_P+o(1),
                                                                    \tag{6}
$$
$\mathcal C$ 是墙端落在这两段的链。由 WallIntervals (3)，所选链全在两条 $o(m)$ 排的薄层中。外部完整带与薄层首排相邻。链在任何固定孔外区域都沿水平参考格步，因为 $a_e\ge1-\sigma$。若链在这样的区域从墙开始，整个该侧的连续段都处在同一排。近另一面墙的段也在同一**排号**，因为两段高度都和原墙端差 $O(m^{-1/2})$，两侧共用参考格。故即使在中间遇到无标号区，按排号取薄层也不会越过 §2 所用的首排。从墙端到第一个固定孔外区间是在同一公共格邻域中。遇到切口的至多有一个格距的记号偏移时，直接按实际端排归属，穿隙为斜接触而非链步。

链的精确代价是
$$
    \sum_{e\in P} b_e^2/a_e
       =\sum_{e\in P}(1-a_e)(1+1/a_e)\ge 2\sigma=E g^2 .
$$
在公共格区域，一条链步的收费有
$$
       r_P b_e^2/(g a_e)\le l_e b_e^2/g
               \le l_e g |\Delta W_e|^2 .
$$
因此 (6) 中扣除 $|\xi|\le\rho$ 的链步按 (1) 的实际费用后，余下至多两倍该薄层在 $|\xi|>\rho$ 上的三向功，加 $o(1)$。不同链不共边。这是逐链的一侧估计，不把其余边的功反向算给链。对每个固定 $\rho$ 按 [ThinLayer §5](ThinLayer.md) 先去掉交点的固定小邻域，再用 FrontLoad (1) 计四个交点，最后缩小邻域和 $\rho$，得
$$
       \limsup E g(B_x-B_{\rm out})
                    \le 2\sum_i P_{*,i}+\mathcal T
                    \le C L_h+\mathcal T .                        \tag{7}
$$
在 $G$ 有界或精确宽度时，FrontBudget (2) 还给
$$
                    2\sum_i P_{*,i}\le L_h-D_{\rm in}^{\rm tot}.
                                                                    \tag{8}
$$
(4)–(7) 与 NormWork 的远墙下界给 (2)。再用 (8)，右端可取 $2+L_h+D_{\rm in}^{\rm tot}+\mathcal T$，从而有 (3)。$\square$

## 4. 何时可去掉 $\mathcal T$

若有 [AllTips (1)](../bulk-jumps/proofs/AllTips.md) 第一行在当前参数带成立，且
$$
 X=O(m),\qquad M=m^2\max_i|f_i|=O(m^{-.111}),
$$
则 $\mathcal T=0$。确实 $P$（按 AllTips 的记号）为 $O(m^{-1})$，用 $r_P/a_e\le l_e$ 和 $1/g=O_G(m)$ 即可。该文第三行在同样的输入下也给出所用的 $X=O(m)$。每个第一重极限中取零，此处不需要一个共同的衰减速率。若只有 $X=o(m^2)$，不能据此前提略去 (1)。

**范围区分。** [SeventhRadius §4](../bulk-jumps/proofs/SeventhRadius.md) 有明确的参数扩张范围。AllTips 在充分小固定正孔带写成。把它的全部中间估计推到第七宽度需要另核其适用范围。为使接口可独立检查，此处把去掉 $\mathcal T$ 的输入单列。对所有实际边的孔尖功也没有使用更强的断言。

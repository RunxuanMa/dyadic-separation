# 第一深窗中同一排的两次增高还不够

[VerticalRelay](VerticalRelay.md) 与 [CornerRanks](CornerRanks.md) 强迫在竖力路径上出现第二份增高，但允许两条相邻横步完成。这里在 $4m^2-3k^2=1$ 的网格上排除最后这一种单独承担传力的可能。要为**每条**最短贯穿链付清它的平方和。只按一次增高的模计价时，同排两步可能重复使用同一份竖力；两步均半价又会漏掉孤立的大步。

## 1. 有限点数的结论

沿用 VerticalRelay §1 的 $G_m,\ s_n,t_n,\ a_n,\ \mathfrak l_n,\ \mathfrak p,\ \mathfrak p_0,\ \mathcal E$。$4m^2-3k^2=1$，$g=m-\alpha k>0$，故 $G=\lim mg=1/8$。取靠零充分近的固定正孔紧带。在密墙定向下，$\mathcal E$ 包括所有 $m$ 步左右贯穿接触链 $P$ 的步，并加入 $|\xi_e|>R_m+3D_m/2,\ |d_{e,x}|>.9$ 的远翼接触。路径按实际竖力分解，力先除以上墙反力，$h_e=|d_{e,y}|/g$。对每一路 $\pi$ 定义
$$
  L_2(\pi)=\sum_{e\in\pi\cap\mathcal E}h_e
       -\max_{A\subset\pi\cap\mathcal E}\sum_{e\in A}h_e ,        \tag{1}
$$
最大值只允许下列三类 $A$：

* 空集；
* 任一单步；
* 同一条 $P$ 上任意两步。

两步不必相邻。若只计一路经过的一条 $P$，则允许去掉最大和次大两步。因此 $L_2>0$ 比 VerticalRelay 中的 $L>0$ 强。

**定理 1**　有固定 $z,c>0$，使对所有充分大的上述网格、每个 $n\in G_m$、开子窗 $s_n<E<t_n$ 中满足 $\mathfrak l_n(E)\le a_n+z$ 的位置，有以下结论。

1. 每个闭约束全局最优者上的每份非零非负自应力及每种路径分解都满足
$$
            \boxed{\quad\mathfrak p_0\{\pi:L_2(\pi)\ge10^{-4}\}
                                                    \ge c.\quad}   \tag{2}
$$
真跳时每个最优者都有这样的自应力。
2. 对正则点上归一前 $B_y\ge m^{.165}$ 的任一真实得分平衡与任一分解，或有 (2)，或有
$$
                             \mathcal R_{C,\rho}\ge c             \tag{3}
$$
其中 $\mathcal R$ 为 [RankVariation (6)](RankVariation.md) 的实际接触加权投影延拓费用。这里可先给定任意固定 $C>0$，再取 $\rho,c,z>0$。
3. 在这段开子窗的前 $z$ 个归一化损失单位中，凡有一份最优者、平衡和竖力路径分解同时违反 (2) 和 (3) 的正则点，只能承担 $O(m^{-(r_{\rm win}-.165)/2})$ 的连续损失。这里包括可以选择小上墙力的正则点。总下降仍按 [ForcedFlow (3)](ForcedFlow.md) 在严格开窗内分解，不计端点跳幅。

(2) 要求的是删去所许两步后还剩固定正的总增高。它允许在同排有第三、第四步，也允许在一条整链之外有远翼增高。它没有断言每条路都经过两条整链。

## 2. 一段单调横步的计价

**引理 2**　设 $x_i\ge0$ 为一张有限列表，$\sum x_i\le1$，$s_2=\sum x_i^2$。置 $\kappa=.518,\ c_*=.198$。可以给每项赋 $w_i\in[0,1]$，使
$$
  \begin{split}
       &\kappa x_i\le w_i\le5 x_i,\qquad
                                 w_i+w_j\le1\quad(i\ne j),\\
       &\sum_i w_i x_i\ \ge\
           s_2+c_*\operatorname{dist}(s_2,\tfrac12\mathbb Z).       \tag{4}
  \end{split}
$$
第一行的下界要同时用于整链以外的余力。第二行中到半整数的距离在同一链的各段累加以后仍有用。

**证明。** 忽略空表。取 $x=\max x_i$，放在首位。若 $x<.2$，取 $w_i=\min(.5,4x_i)$，则 $w_i\ge2.5x_i$，足够。否则以 $b$ 记次大值，余项为空时取零。赋
$$
           w_1=1-\kappa b,\qquad w_i=\kappa x_i\quad (i>1).
$$
由 $x+b\le1,\ b\le1/2$ 得第一行。设 $T_2=\sum_{i>1} x_i^2$，则
$$
        \sum w_i x_i-s_2=x(1-x)-\kappa bx-(1-\kappa)T_2.         \tag{5}
$$
当 $.2\le x\le.5$，有 $b\le x,\ s_2\le x$，故右边至少
$$
           2\kappa x(.5-x)+(1-\kappa)(x-s_2)
                              \ge c_*(.5-s_2).
$$
当 $.5\le x\le1$，用 $b\le1-x,\ T_2\le(1-x)^2$。因 $c_*<1-\kappa$，距离函数一 Lipschitz，只需在 $b=1-x,\ T_2=(1-x)^2$ 检验。这时 (5) 等于 $(1-\kappa)(1-x)(2x-1)$。置 $y=2x-1\in[0,1]$，$s_2=(1+y^2)/2$。所需仅为
$$
                  (1-\kappa)y(1-y)\ge c_*\min(y^2,1-y^2).
$$
在 $0<y\le1/\sqrt2$ 用 $(1-y)/y\ge\sqrt2-1$；在 $1/\sqrt2\le y<1$ 用 $y/(1+y)\ge\sqrt2-1$。$(1-\kappa)(\sqrt2-1)>.198$，端点直接成立。$\square$

## 3. 竖力的下界

先在 [ChainRanges 定理 2](ChainRanges.md) 的任一种序列上工作，$\mathfrak l_n(E)=a_n+o(1)$，并取 $\epsilon=.0012$。以下 $L=1.004$，$\rho_P=g\sum_P r_P$（与延拓的半径 $\rho$ 不同）。$\rho_P$ 有界，$r_P$ 是包含墙端的最小水平流。置 $E_0=\lim E\in[1.29130,1.29600]$，由 [NineBands](NineBands.md)、[WallExcursion §1](WallExcursion.md) 可用此范围。允许继续取收敛子列。

在每条 $P$ 上按 ChainRanges 推论 3 分段，只对保留步用 (4)，$x_i=h_i/L$，其余整链步权重置零。等高步没有竖流。对 $\mathcal E$ 中非整链的步取 $w_e=\min(1,4h_e)$。每个物理步只取一个权重。对一路置
$$
                       N(\pi)=\sum_{\pi\cap\mathcal E} w_e .
$$
由 ChainRanges 引理 1，任一实际竖力路径经过同一 $P$ 的步都在同一单调段内，故
$$
                        N(\pi)\le1+5 L_2(\pi).                    \tag{6}
$$

写 $\delta_P$ 为 $P$ 上未保留步的 $h_e^2$ 之和。由 ChainRanges (2) 的竖功估计及 $r_P\le l_e a_e$，有 $g\sum r_P\delta_P=o(1)$。每条链上 $\sum h_e^2=E+O(g^2)$，见 VerticalRelay §3。对该链的 (4) 求和，使用到加法子群的距离的次可加性，再用距离函数一 Lipschitz，得到
$$
 \sum_{e\in P} h_e w_e\ge
     \frac{E+c_*\operatorname{dist}(E,\tfrac12 L^2\mathbb Z)}{L}
                    -C(\delta_P+g^2).
$$
在所取极限范围，最近的格值为 $3 L^2/2$，且
$$
         \frac{E_0+.198(1.5 L^2-E_0)}{L}
                        > 1.0287 E_0,\qquad
                          2\kappa/L>1.0287.                        \tag{7}
$$
按最小水平流对应的竖力 $g r_P h_e/a_e$ 计费，得到 $\int N\,d\mathfrak p$ 的这部分至少为 $1.0287 E\rho_P-o(1)$。

还要计入 [VerticalRelay §3](VerticalRelay.md) 中远翼的 $W_{\rm out}$。那里按每步扣掉上述最小流后的实际剩余荷载 $\widehat l_e$ 计，整链外不扣。在远翼横步上，
$$
        2W_{\rm out}=\sum_{\rm 远翼横步}g\widehat l_e h_e^2+o(1).
$$
确实这里是固定外部紧集，$h_e$ 一致有界，$|\Delta W_e|^2=h_e^2(1+O(g^2))$，余功有界。对于保留的整链步，$w_e\ge\kappa h_e/L$，未保留者只损失 $o(1)$ 竖功。其余横步按 VerticalRelay (5) 有 $\sum g\widehat l_e h_e(h_e-1)_+=o(1)$，所以 $\min(1,4h_e)$ 满足所需的积分下界。于是
$$
         \int N\,d\mathfrak p\ge
                 1.0287(E\rho_P+W_{\rm out})-o(1).
$$
这是将同一权重乘上分开的荷载再相加，并没有让同一条路径在两类计数中各支出一次。

由 VerticalRelay (3)，得到
$$
  \liminf_m\int N\,d\mathfrak p\ge
      1.0287(1-E_0/48)-C D>1.0009-C D.                            \tag{8}
$$
这里 $1/48=G/6$，所以本证明针对指定网格。如果 $G=1/2$，(8) 不能给出大于一的下界。

## 4. 从积分回到开窗

若 (2) 左边趋零，将这些例外路径及有体力端点的路径标出。它们的总质量趋零。因 $w_e\le5h_e$，由 FlowTightness (1) 及 TipBalance (1)，这些路径对 $\int N$ 的贡献上极限至多 $C'\sqrt D$。具体地，先去两个固定水平孔尖小块，费用 $o(1)$，其余链步有固定孔外余量，另用远翼估计。其余路径按 (6) 支付，$\mathfrak p$ 总质量 $1+o(1)$，所以
$$
           \limsup_m\int N\,d\mathfrak p
                              \le 1.0005+C'\sqrt D .
$$
在取序列前先令固定正孔带充分靠近零，便与 (8) 矛盾。所得严格余量不要求外部匹配估计的常数对孔径一致。

若定理 1 前两项任一没有共同参数，对固定 $C$ 取 $\rho=c=z=1/j$，递增地取网格及反例，固定反例类型及正孔极限。自应力时 (2) 左边趋零。真实平衡时还同时有 $\mathcal R_{C,1/j}\to0$。两者均回到刚排除的序列。真跳时自应力存在性按 [FirstClean 推论 2](FirstClean.md)。其余正则点的损失估计直接由 FirstClean (2) 的小上墙力包络给出。$\square$

[有理数核验](../certificates/pair_relay.py) 复算了 (4)、(7)–(8) 和端排余量。该证明仍允许三步以上的同排累增，或经过不同排的实际传力。

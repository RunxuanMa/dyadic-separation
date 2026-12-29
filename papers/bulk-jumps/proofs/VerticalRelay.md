# 第一深窗的竖力必须遇到大弯折或多次增高

在 [ForcedFlow](ForcedFlow.md) 的估计中，整链流允许集中到一条横排。本篇不要求承压的排数增长，也不要求在一个间距区间里保持同一份最优者或受力图。对两类压力点都证明，底墙至顶墙的实际竖力中，必有正量在斜切线附近经过一次大于 $1.01g$ 的横向弯折，或有正量在去掉一路最大的横向增高后仍有固定正量的 $g$ 级增高。后者允许在同一排上发生。

## 1. 有限点数的结论

取 $0<c_0\le mg\le .51$，[ForcedFlow 定理 1](ForcedFlow.md) 的 $G_m,\nu=.165,r_{\rm win},s_n,t_n,a_n$。孔半高 $D_m$、斜向支撑 $R_m$ 取当前参数的连续孔，用 $w=(y-1/2)/\sqrt3,\ \xi=x-1/2$。置
$$
                  \mathcal T_m=\{D_m\le |w|\le R_m,\quad
                                        |\xi|+|w|=R_m\}.
$$
位置距离用 $(\xi,w)$ 的最大模。以 $P,r_P$ 表示 [IntegerPaths](IntegerPaths.md) 的整链和最小水平力。所有力均先除以上墙反力 $B_y$。按 [FlowTightness §1](FlowTightness.md) 取实际竖力的**任一**路径分解 $\mathfrak p$，用 $\mathfrak p_0$ 表示其中从底墙到顶墙的部分。

记 $\mathcal E$ 为所有 $P$ 上的边，另加入 $|\xi_e|>R_m+3D_m/2$ 且 $|d_{e,x}|> .9$ 的接触。下标 $e$ 用实际中点。对一路 $\pi$，记
$$
 h_e=|d_{e,y}|/g,\qquad
  L(\pi)=\sum_{e\in\pi\cap\mathcal E}h_e-
                              \max_{e\in\pi\cap\mathcal E}h_e .
$$
空集最大值取零，无竖流的边不在路径上。

**定理 1**　固定 $0<\eta<.1$。取靠零充分近的固定正孔紧带。有常数 $z>0,\ c>0$ 使对充分大的网格、所有 $n\in G_m$，在起始开子窗 $s_n<E<t_n,\ \mathfrak l_n(E)\le a_n+z$ 上有以下结论。考察任一闭值最优者上的非零非负自应力，或正则点上的真实得分平衡且归一前 $B_y\ge m^{.165}$。则每一份 $\mathfrak p$ 都满足二者至少其一。

1. 有 $\mathfrak p_0$ 质量至少 $c$ 的路径经过某个 $e\in P$，有 $h_e>1.01$ 且
$$
               \operatorname{dist}((\xi_e,w_e),\mathcal T_m)
                                                  <3\eta D_m .
$$
2. 有 $\mathfrak p_0$ 质量至少 $c$ 的路径满足 $L(\pi)\ge .002$。

两项都对每份允许的密墙定向使用相应坐标。$c$ 可以依赖正孔带，不能将它当成零孔极限的绝对下界。

**对连续损失的推论。** 在上述开子窗的前 $z$ 单位归一化损失中，凡正则点上存在一份最优者、平衡与竖力分解使两项都不成立，这类点只能承担 $O(m^{-(r_{\rm win}-.165)/2})$ 的连续损失。这里加回所有存在小上墙力的点，按 [FirstClean (2)](FirstClean.md) 即可。若无真跳，$z-o(1)$ 的损失必须由每份平衡和分解都满足以上必要条件的正则点承担。在有真跳时仍按 ForcedFlow (3) 只计窗内截断的右跳。

## 2. 余力只需付三分之一

先在 [FlowTightness §1](FlowTightness.md) 的序列上证明各项，特别是起始损失差为 $o(1)$。置
$$
              B_{\rm path}=\sum_P r_P,\qquad \rho=g B_{\rm path}.
$$
则
$$
             0\le B_x-B_{\rm path}\le m/3+o(m).                   \tag{1}
$$
这里 $B_y=1$。这是把整数步数代价和三晶向结合所得的估计。

令 $a=|d_{e,x}|,\ b=|d_{e,y}|$，$\widehat q_e=\widehat l_e a$ 为扣掉整链最小流以后的横流。由 [IntegerPaths (1) 的证明](IntegerPaths.md)，沿剩余横流分解，每条正流量的左右贯穿路至少 $m+1$ 步，每单位流的 $\sum(1-a)$ 至少 $1+\sigma$。故
$$
             (1+\sigma)(B_x-B_{\rm path}-F)
                          \le\sum_e\widehat q_e(1-a).
$$
每条边都有 $\widehat q_e(1-a)=\widehat l_e b^2 a/(1+a)$。在任一固定外部紧集上，斜步系数为 $1/3+o(1)$，横步的全部 $\sum\widehat l_e b^2=O(g)$ 由局部平方和及 FirstClean (9)。孔附近可以先用 $1/2$。这里
$$
    \lim_{\delta\downarrow0}\limsup_m\quad
            \frac1m\sum_{\operatorname{dist}(e,K)\le\delta}
                                          l_e b^2=0 .            \tag{2}
$$
事实上在 $|w|<D$ 的紧子带由 [VerticalCone §3](VerticalCone.md) 的局部应力张量在孔内和孔边没有质量。$yy$ 分量在每条宽 $\epsilon$ 的水平带内质量至多 $C(\epsilon+1/m)$，按水平截线积分即得，故再耗尽到两端无妨。全域 $\sum l_e b^2\le\ell(1+F)$，合并即得 (1)。这个论证只在计算流量后取极限，未假设有限点集可在孔边补网。

## 3. 由功转成按步计费

记
$$
  W_{\rm out}=\frac g2\sum_{|\xi_e|>R_m+3D_m/2,\ |d_{e,x}|>.9}
                               \widehat l_e|\Delta W_e|^2 ,
       \qquad W=(s u,v).
$$
这里所有所用边都在固定外部紧集。过子列使 $\rho,E,W_{\rm out}$ 各自收敛。用 [ForcedFlow (4)](ForcedFlow.md) 和 [VirialRemainder §§2–3](VirialRemainder.md) 的六处非正上极限，保留所需的余功，得到
$$
              1\le E\rho+EG/6+ W_{\rm out}+C D+o(1).              \tag{3}
$$
逐项核对。墙项和整链加回项至多 $\sigma(B_x+B_{\rm path})/g+o(1)$，由 (1) 给出前两项。围域以外的余力在 $|\xi|\le R+D$ 只付 $CD$，见 [AllExterior §4](AllExterior.md)。余下两翼斜步也只付 $CD$，见 [OuterWork (2)](OuterWork.md)。多留的窄带 $R+D<|\xi|\le R+2D$ 的余力横步功至多 $CD$，由该文 §2 的 $\mathcal A\le 2(G/s)\mu$。对宽度 $O(D)$ 的截段，$\partial_w v$ 积到补墙两端只收横宽，$\partial_x u$ 只在 $|w|\le D$ 可能非零，且每一水平截面至多付一。正好在分界竖线上的横步余功也无质量。在 $|w|>D$ 的稍小完整带用 [VerticalWork (6)](VerticalWork.md) 即可，在 $|w|<D$ 它只在可数多条水平线上，含 $|w|=D$ 的交点用 ProjectedMass (10) 排除。各次耗尽都在固定孔下进行，$C$ 对小孔一致。

按路径取下述非负读数，每步至多一
$$
        \phi(h)=\min(1,4h),\qquad N(\pi)=\sum_{e\in\pi\cap\mathcal E}
                                                       \phi(h_e).
$$
令 $\rho_{>}=g\sum_{P:\max_{e\in P}h_e>1.01}r_P$。我们证明
$$
               \int N\,d\mathfrak p
                     \ge 1.17 E\rho-.41\rho_{>}+2W_{\rm out}-o(1).
                                                                    \tag{4}
$$

**各链。** 每一条 $P$ 上逐边有 $a\ge1-\sigma$，因此
$$
 \sum_{e\in P} h_e^2=
       g^{-2}\left(2\sigma-\sum_{e\in P}(1-a)^2\right)=E+O(g^2).
$$
$\Phi(t)=\sqrt t\,\phi(\sqrt t)=\min(\sqrt t,4t)$ 是凹函数，原点值为零。在总和固定、各项至多 $L^2,\ L=1.01$ 时，$\sum\Phi$ 在尽量装满各项时最小。这可通过一次只变两项向端点移动来证。所计能量落在 $[1.28,1.31]$（或有 $o(1)$ 误差），故当整链都不过界时
$$
      \sum h_e\phi(h_e)\ge L+\sqrt{E-L^2}-o(1)\ge 1.17 E-o(1).
$$
最后一步用凹性在两端检验。无上界时，仍有 $\sum\Phi(h_e^2)\ge\sqrt E-o(1)\ge1.17 E-.41-o(1)$。实际按最小横流计的贡献为 $g r_P\sum h_e\phi(h_e)/a_e$，求和给 (4) 前两项，误差用 $\rho=O(1)$。

**余力。** 在外翼，$|\Delta W|^2=(1+O(g^2))h_e^2$。故余力对 $\int N$ 的贡献至少为 $2W_{\rm out}-o(1)$，只需证明
$$
  g\sum_{\text{外翼横步}}\widehat l_e h_e(h_e-1)_+\to0 .          \tag{5}
$$
它的局部极限由两倍的横步余功测度控制。在 $|w|>D$ 完整带内部格点有 $0\le v\le1$ 到 $o(1)$，证明见 [ProjectedMass §3](ProjectedMass.md)。在水平墙上只可能有至多可数多个顶、底排横移变差的原子位置；由该文 (10) 均无质量。竖墙用上段的逐列估计。在中央开带余功只支撑于至多可数条水平线，分别应用该文 §3 的单线比较，另加 $|w|=D$ 两线。该比较在每条线上除可数多个位置外给 $0\le v\pm u\le1$ 到 $o(1)$，含所有趋向相应点的格位序列。可数个坏点仍用 (10)。这就证得 (5)。在同时属于外翼和某一条 $P$ 的边，两项相加至多计原荷载一次。由此得到 (4)。

## 4. 正量路径

设在一列所选点和分解上，定理第一项的路径质量趋零。将所有这些路径及端点涉及体力的路径标为一，其余标为零。按 [WallExcursion (3)](WallExcursion.md)，非邻近 $\mathcal T_m$ 的链上大步本身合计竖力趋零。邻近段则有固定离孔余量，或可由 [TipBalance (1)](TipBalance.md) 略去。为具体起见，可在全部链上略去两个固定的水平孔尖小矩形，所略的 $\sum l_e |d_{e,y}| h_e=o(1)$。其他链步的极限位置留在固定外部紧集，因为 $|w|\ge D$，与孔的交只在两尖。于是按 FlowTightness (1) 第一行和 $h_e>1.01$，全部链上此类大步合计竖力趋零。每条被计入 $\rho_{>}$ 的链至少有一条这样的步，竖力至少 $1.01g r_P$，所以
$$
                            \rho_{>}=o(1).
$$

由 (3)–(4) 及 $W_{\rm out}\ge0$，
$$
   \liminf_m \int N\,d\mathfrak p
          \ge 1.17(1-1.31\cdot .51/6)-C D>1.03                  \tag{6}
$$
对靠零充分近的正孔成立。若第二项的路径质量也趋零，仍把体力端点列入例外。对其余路径，去掉最大横向增高步后合计不足 $.002$，故 $N\le 1+4\cdot .002$。在例外路径上用 $\phi(h)\le4h$，略去同样两尖后，FlowTightness (1) 给
$$
                      \limsup_m\int N\,d\mathfrak p
                                    \le 1.008+C'\sqrt D .
$$
$D$ 足够小时矛盾。这里先选择孔带，两个数值余量才用于固定正孔上的序列反证。若不存在定理的共同 $z,c$，取 $z=c=1/j$，递增取网格和反例，固定正孔子列后就会给出刚排除的情形。非零自应力必有 $B_y>0$，真实平衡的体力按 ForcedFlow §1 归一。定理证毕。$\square$

[整数核验](../certificates/vertical_relay.py)检查了本文与 WallExcursion 的数值余量及几个有限的传递步骤。

**仍允许的现象。** 两次增高可以在同一实际接触排上，或者在相距许多排的位置发生。$L$ 的正下界也允许第二部分分成很多小步。第一项没有把整个传力方向固定在同一条斜格线上。这是对跳跃或高压正则平衡的共同限制，不是有限点数的真跳判据。

# 整段缺位点数的实际可行端点

本篇用不带权的近容量估计推出一个带权的**下界**。它把有限正孔下的排高表常数转到一整段几乎满网的真实堆积端点。允许缺位的位置完全未知，也允许错配量随网格增长。

**定理 1**　给定 $0<\epsilon<1$，取 $\alpha=\sqrt3/2$，整数 $m,k$，
$$
  0<g=m-\alpha k\le m^{-\epsilon},\qquad
  N=\left\lceil\frac{(2m+1)(k+1)}2\right\rceil .
$$
当 $m\to\infty$，在**全部整数** $N-m^{1-\epsilon}\le n\le N$ 上一致有
$$
     \boxed{\quad
       \frac{2(m-1/T_n)}{g^2}=E_*+o_\epsilon(1),
       \qquad T_n=\frac1m+\frac{g^2}{2m^2}
                                  (E_*+o_\epsilon(1)).
     \quad}                                                       \tag{1}
$$
这里 $T_n$ 是允许任何构型的最大可行间距，$E_*=D(\sqrt3)$ 见 [TableThreshold](TableThreshold.md) 和 [TableRecursion](TableRecursion.md)。当 $n=N,\ mg=O(1)$，上侧有 [FullEndpoint](FullEndpoint.md) 的 $O(m^{-1/5})$ 余项，另有 [FullTransfer](FullTransfer.md) 在 $1/m$ 左侧和该点的折点结论。缺位情形的 (1) 不自动给出折点类型。

## 1. 从容量亏损转为得分亏损

以互距至少一的物理边长 $\ell$ 计，
$$
 P(\ell)=\ell^2/\alpha+c_s\ell,\qquad c_s=1+1/\sqrt3,\qquad
 d_c=1+(P(\ell)-p)_+ .
$$
设 $Y$ 是**任意** $p$ 点构型，$d_c=o(\ell)$。取单位方形 $Q$，以 $U$ 为其均匀概率测度的距离势，$o$ 为方心，$h=U-U(o)$，$B_1=\int_{\rm 一边}h$。$S$ 在单位方形计。

**引理 2**　存在 $p_0=\lfloor\ell^2/\alpha\rfloor$ 点的子构型 $X$，满足
$$
                 S(X/\ell)=\mathcal B_{p_0}(\ell)+O(p_0 d_c).     \tag{2}
$$
这里 $\mathcal B$ 正是 [OuterResonance](../../paths/OuterResonance.md) 的参照项，子构型保持原间距。进一步，对原构型有
$$
 S(Y/\ell)=
  \tfrac12p^2\mathcal E(\mathbf1_Q)+p c_s\ell B_1
          -p(p-\ell^2/\alpha)\int_Q h+O(p d_c).                   \tag{3}
$$
这一步不依赖 $m,k$ 或全局得分最优性。

**证明。** 先有以下求积式。若固定 $\phi\in C^2(Q)$ 在四面墙上的积分都为 $B_\phi$，则
$$
     \sum_{Y}\phi(y/\ell)
       =\frac{\ell^2}\alpha\int_Q\phi
                        +c_s\ell B_\phi+O_\phi(d_c).              \tag{4}
$$
使用 [LatticePhases 第 5 节](../../paths/LatticePhases.md) 说明的带 $d_c$ 依赖的 [SquareSurface](../../square/SquareSurface.md) 估计。补点至极大只增加 $O(d_c)$ 个点，三角形最大边长超额的总和、例外墙步数以及非例外墙步的总误差都是 $O(d_c)$。若为一般位置把边向外微移 $O(\ell^{-3})$，可以相应平移并使用新边长归一，所有总误差为 $o(1)$。

对这张剖分用 [WeightedSurface (2)](../../paths/WeightedSurface.md) 的角度计数，权为光滑 $\phi$。在每个内片将按角度的顶点平均换成面积平均，误差 $O_\phi(\ell^{-2}+\eta_T/\ell)$，再以实际面积代替标准面积的总误差为 $O_\phi(\sum\eta_T)$。墙步及梯形以中点权计的总误差 $O_\phi(1)$。在所得两倍差值中，每个非例外步贡献
$$
       \left(1-\frac{2 y(u+v)}{\sqrt3}\right)\phi(m_e/\ell),
$$
$y$ 是沿墙步长，$u,v$ 是两个端点墙深。在两面密墙，系数为 $y$ 加可求和误差，在另两面墙为 $y/\sqrt3$ 加可求和误差，误差和 $O(d_c)$。每个例外步付有界代价。各墙作中点求积，再除以二得到 (4)。不需要带权极值估计中用来选择晶向的权函数假设，晶向已由不带权估计给出。

由 [SquareSurface 定理一](../../square/SquareSurface.md)，$p=P(\ell)+O(d_c)$。删去 $p-p_0=O(\ell)$ 个距物理方心至多 $C\sqrt\ell$ 的点。这样的点足够，因为物理半径 $C\sqrt\ell$ 圆盘之外的点分配面积 $\alpha$ 的截断胞后只能占用方形加宽 $1/\sqrt3$ 且圆盘缩小 $1/\sqrt3$ 后的外部，故个数至多
$$
        \ell^2/\alpha-(\pi C^2/\alpha)\ell+O(\ell)+O(C\sqrt\ell),
$$
$O(\ell)$ 项常数与 $C$ 无关。又 $p\ge p_0$ 对充分大的 $\ell$ 成立。因为 $h$ 在方心为零且二阶导数有界，每个删点的 $h$ 为 $O(1/\ell)$。故对 $\phi=h$，(4) 左边可以换为 $\sum_X h(x/\ell)$，误差量级不变。

对 $Z=Y,X$ 任一种集合，令 $r=|Z|$，$\mu$ 为缩至单位方形的经验概率。则
$$
                      |\mathcal E(\mu-\mathbf1_Q)|=O(\ell^{-2}). \tag{5}
$$
把每点均匀摊至截断胞的面积 $\alpha/\ell^2$ 的可测子集，位移 $O(1/\ell)$。所得密度常值 $\ell^2/(\alpha r)=1+O(1/\ell)$ 乘一个集合的示性函数。越出方形的部分质量为 $O(1/\ell)$，故与均匀概率总变差为 $O(1/\ell)$。这项的自能量及与摊开差的交叉能量均为 $O(\ell^{-2})$，交叉项用位移的 Lipschitz 界。摊开差的自能量按两个点的位移取距离核的混合差。不同点单位坐标距离 $r_{ij}>4/\ell$ 时为 $O(\ell^{-2}/r_{ij})$，用分离与环带计数，平均倒距离有界。更近的点及自项只占 $O(\ell^{-2})$ 的配对比例，混合差为 $O(\ell^{-1})$。这就证明 (5)。

用 (5) 展开
$$
  S(Z/\ell)=\tfrac12r^2\mathcal E(\mathbf1_Q)
               +r\left(\sum_Z h(z/\ell)-r\int_Q h\right)+O(r).
$$
对 $Y$ 得 (3)，对 $X$ 则 $p_0-\ell^2/\alpha=O(1)$。后者的面积参数 $a=\alpha p_0/\ell^2$ 满足 $1-a=O(\ell^{-2})$，$\|\rho_a-\mathbf1_Q\|_1=O(\ell^{-2})$。连续势一致差 $O(\ell^{-2})$，且 $\tau_a-U(o)=O(\ell^{-2})$，由方心对称及 [PopulationThreshold (6)](../../square/PopulationThreshold.md)。所以在体项和表面项中换为相应的 $a$ 只花 $O(p_0)$，得到 (2)。

## 2. 端点压缩与累计空位

对 (1) 的下界照 [FullEndpoint 第 1 节](FullEndpoint.md)，取任一固定能量 $E<E_*$ 的提升比较，并删去任意多余点。对上界取任意固定 $E>E_*$，试验 $\ell=m-Eg^2/2$。若能容纳所列某个 $n$，则
$$
  d_c\le 1+(P(m)-n)_+\le C(1+mg+m^{1-\epsilon})=O(m^{1-\epsilon}),
$$
因为 $P(m)-N=(m+1/2)g/\alpha+O(1)$。由引理 2，取出的 $p_0$ 点构型有得分亏损参数 $d=O(m^{1-\epsilon})$，且 $a\to1$、$a\le1$。以指数 $\epsilon/2$ 使用 [TableThreshold 定理 3 第 2 项](TableThreshold.md)，应有 $d>m^{1-\epsilon/2}$，矛盾。这证明 (1)，并没有假定任何点数的最密构型可以补成整网。

把 $M(\ell)$ 记为单位分离的容量。上面的反证直接给出对各固定 $E>E_*$，
$$
               P(m-Eg^2/2)-M(m-Eg^2/2)>m^{1-\epsilon}              \tag{6}
$$
对充分大网格成立。实际上可先把右端换成任意固定倍数。在分界另一侧固定 $0<E<E_*$，有 $M(m-Eg^2/2)\ge N$。故这里可以同时看到许多点数的最大半径，而不能把各自的末端计作内部真跳。

**另一符号的一条排除。** 若 $-m^{-\epsilon}\le g<0$，在 $\ell=m$ 本身也有 $P(m)-M(m)>m^{1-\epsilon}$。若否，引理 2 产生 $d=O(m^{1-\epsilon})$ 且 $a\to1$ 的子构型，与 [TurningPaths 定理 1](../../paths/TurningPaths.md) 中 $g\ge-o(1/m)$ 矛盾，因为 $|4m^2-3k^2|\ge1$。这不给出负错配侧真正端点的精细修正。

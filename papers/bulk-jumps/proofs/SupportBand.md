# 在第一深窗内预先指定压力

正则损失按得分积分时，只能直接挑出压力很大的一些点。[PressureChords](PressureChords.md) 能挑斜率，但选出的支撑位置未必在 [FirstClean](FirstClean.md) 给出完整标号的那一小段得分内。这里把带斜率的最优值本身用于点数比较。在同一个网格、同一批整数上，对**整段预定斜率同时**恢复孔外全部标号及两翼预算。不对跳数、换支次数或各修补的得分误差趋零速度作假设。

## 1. 能量与带斜率的损失

用 [ShiftWindow](ShiftWindow.md) 的充分小固定正孔紧带和 $B_m$，$0<c_0\le mg\le.51$。先把带略微扩大。选
$$
 0<r_0<r_1<\kappa<\gamma<1/6,\qquad
 \kappa>1/10,\qquad
 0<\beta\le\min\{.001,(1-6\gamma)/10\}.
$$
记 $J_m=[m^{r_0},m^{r_1}]$，$\Delta=2m^{-\kappa}$，
$R_m=\lceil C_*m^{2-\gamma}\rceil$，$C_*$ 取到同时适用于 [WedgeTransfer](WedgeTransfer.md) 和 ShiftWindow。$R_m$ 在本篇只记点数差。用 ShiftWindow §5 的门槛 $e_j$（实际亏损 $D_j\le m^\beta/2$ 的最后位置）和 [WindowSum (4)](WindowSum.md) 的开窗 $(u_j,v_j)$。写
$$
 \begin{aligned}
 \ell(E)&=m-Eg^2/2,\qquad t_m(E)=1/\ell(E),\\
 Z_j(E)&=\frac{F_j(1/m)}j-\frac{\ell(E)}{mj}F_j(t_m(E)),\\
 A_j&=e_j-m^{-r_0/2},\qquad D_j^*=e_j+\Delta/4,\\
 B_j(q)&=\min_{A_j\le E\le e_j}\big[Z_j(E)+q(e_j-E)\big].
 \end{aligned}                                                     \tag{1}
$$
$Z_j$ 是物理得分损失，和 $\mathfrak l_j$ 一致相差 $O(1/m)$，右迹也如此。用任意可行 $X$ 代替全局最优者时，$Z_j(E;X)$ 使用真实物理得分 $S(X)$ 代替 $\ell F_j$，同一误差界成立。$Z_j\ge0$ 递增、左连续，故极小值可达。$[A_j,D_j^*]\Subset(u_j,v_j)$，由 ShiftWindow 的门槛离端点至少 $\tfrac12\log^{-3}(2m)$ 得到。

**定理 1**　存在 $\delta>0$ 和 $G_m^*\subset B_m$，有
$|B_m\setminus G_m^*|=O(m^{2-\delta})$。对所有 $n\in G_m^*$ 和 $q\in J_m$ 同时成立以下结论。

1. $0\le B_n(q)\le C$，(1) 的极小化区间可扩大为 $[A_n,D_n^*]$，极小点集 $\mathcal M_n(q)$ 不变。每个 $a\in\mathcal M_n(q)$ 都有
$$
       e_n-C/q\le a\le e_n,\qquad
       a\text{ 是真跳或连续下折位置}.                              \tag{2}
$$
2. 令 $N=n-R_m$。对任意序列 $q=q_m$ 及满足
$$
 A_n\le E\le D_n^*,\qquad
             Z_n(E;X)+q(e_n-E)\le B_n(q)+o(1)                       \tag{3}
$$
的可行构型，都有 $d\le C$ 和
$$
   \boxed{\quad
       \frac{F_n(1/m)-S(X)/\ell(E)}n
                    =\mathfrak l_N^+(E-\Delta)+o(1) .\quad}        \tag{4}
$$
因此每个固定孔外紧集含墙角都有完整公共格匹配，物理误差 $O_{\rm loc}(1/m)$。位移极限满足 [WingBudget (1)–(3)](WingBudget.md)。特别适用于**每个** $a\in\mathcal M_n(q)$ 的**所有**闭值全局最优者。轴序可按构型选择。
3. 有
$$
       \sup_{q\in J_m}|B_n(q)-B_N(q)|=o(1),\qquad
       \int_{J_m}q(e_n-a(q))\,d\log q\le C                         \tag{5}
$$
对任意 $a(q)\in\mathcal M_n(q)$ 成立。第二个估计只用带斜率的值函数本身。它允许绝大部分对数斜率的支撑位置比 (2) 更靠近 $e_n$。

这里及下文关于 $o(1)$ 的结论均按上述量词沿任意序列解释。尤其 $q$ 可以在选出 $n$ 后指定。

## 2. 同一块内的单向比较

取 $\zeta=(\gamma-\kappa)/2$，$L=\lfloor m^\zeta\rfloor$。按模 $R_m$ 的余数将 $B_m$ 分成等差数列。每个数列按点数增加的次序切成有 $L$ 项的块。丢掉各尾块，不足 $LR_m$ 项。由 [FirstClean (4)–(5)](FirstClean.md)，有
$$
 \begin{aligned}
    \sum_{j\in B_m}|e_{j+R_m}-e_j|&\le C m^{2-\gamma},\\
              Z_j^+(e_{j+R_m}-C_1m^{-\gamma})&\le C .
 \end{aligned}                                                      \tag{6}
$$
每块包括最末项到下一项的边，下一项可以在扩大带。丢掉这些边上总变差大于 $\Delta/8$ 的块，至多再丢掉 $O(Lm^{2-\gamma+\kappa})$ 项。以下每个保留块中，任两项的门槛相差至多 $\Delta/8$，且
$$
     Z_j^+(e_j-\Delta/2)\le C,\qquad
                     Z_j(E)\ \ge\ m^\beta/2-O(1)
                                  \quad(e_j<E\le D_j^*).
$$
第二式用门槛的定义和固定参照值换算。由于 $q\Delta=o(1)$，下界 $0\le Z_j$ 及 $q(e_j-A_j)\to\infty$，这证明一致有界、扩大区间和 (2) 的位置界。各极小点在扩大区间的严格内部。支撑处的左斜率严格小于 $q$，若连续则右斜率严格大于 $q$，由 PressureChords §2 的严格凹性证明。因此 (2) 的事件判定成立，不把窗的端点算进来。

固定保留块，$i<j$ 为其中任两项。取 $Z_j(E;X)$ 为 (3) 的见证（下标 $n$ 换为 $j$）。有 $Z_j(E;X)\le C+o(1)$，$E\ge e_j-(C+o(1))/q$，且 $E\le e_j$。故 $A_i<E-\Delta<e_i$。于是
$$
 \begin{aligned}
 B_i(q)&\le Z_i^+(E-\Delta)+q(e_i-E+\Delta)\\
       &\le Z_j(E;X)+q(e_j-E)+o(1)
        \le B_j(q)+o(1).                                         \tag{7}
 \end{aligned}
$$
第二行使用 WedgeTransfer (1) 的无缺数版本及 $q\Delta=o(1)$。这里先取精确见证即得块内单向比较。它直接比较任意两项，误差没有乘 $L$。

核对空间尺度的范围。$j-i=hR_m$，$1\le h<L$。在 WedgeTransfer 中用
$$
       \delta_h=h m^{-\gamma}=m^{-\gamma_h},\qquad
       \gamma-\zeta\le\gamma_h\le\gamma .
$$
常数 $C_*$ 的取整只带来相对 $o(1)$ 误差，各孔之间的内外余量仍是 $\delta_h$ 的固定倍数。该文中的目标能量退量 $\Delta$ 与 $h$ 无关。为说明可沿任意这样的变化序列使用原证明，取同一 $\eta>0$ 小于 $.001,(1-6\gamma)/10,(\gamma-\zeta-\kappa)/10$。在 [MovingTest](MovingTest.md) 中的盘半径和、位移和核半径分别取 $O(m^\eta/\delta_h),O(1/(m\delta_h^2)),\rho=\delta_h^2$，由 [MovingDisks (1)–(4)](MovingDisks.md) 对变化余量直接成立。盘碰撞比较、胞误差及卷积层仅用这些界及 $m^{-1}\delta_h^{-4}=o(1)$、$m^{2\eta-2}\delta_h^{-6}=o(1)$。固定尺度的紧性和势的连续模不依赖 $\gamma_h$。[SmoothStrip](SmoothStrip.md) 的补偿用 $m^{\eta-1}\delta_h^{-6}=o(1)$。[WedgeRows](WedgeRows.md) 的坏排和坏线仍用 $.484+3\gamma<1,\ .22-.024>\gamma$，扣宽余量用 $\delta_h m^{2\eta}=o(m^{-\kappa})$。最后 WedgeTransfer 的固定 $\omega$ 接头内高度及 $O(\omega^2)$ 的支撑面积估计不变。先取子列再令 $\omega$ 趋零，即得 (7) 所需的任意序列结论。此处不需要给 WedgeTransfer 中的 $o(1)$ 指定幂次。

## 3. 斜率取并且不放大误差

令 $\epsilon_m$ 为所有保留块、所有前后项、所有 $q\in J_m$ 的 $(B_i(q)-B_j(q))_+$ 的上确界。由 (7) 知 $\epsilon_m=o(1)$。$B_j$ 是仿射函数的下确界，非减、凹。在 $q$ 的对数坐标中有一致 Lipschitz 常数 $C'$。确实对 $q'\ge q$ 用 $q$ 的任一极小点得到
$$
             B_j(q')-B_j(q)\le C(q'/q-1),
$$
按对数距离至多一的区间切分即可。其导数几乎处处是 (5) 的被积函数，这也证明 (5) 的积分界。

取 $b_m=\max(4\epsilon_m,m^{-\zeta/8})$。在 $\log J_m$ 取间距至多 $b_m/(8C')$ 的网，共 $O(\log m/b_m)$ 项。对每块的任一非首项 $j$，若某个 $q$ 有 $B_j(q)-B_{j-R_m}(q)> b_m$，则在某网点上此差超过 $3b_m/4$。在同一网点连续两次这样的超差，后一次的前驱值至少为前一次的后值减 $\epsilon_m$。所以每块每网点至多 $1+2C/b_m$ 次。总共每块去掉首项和 $O(b_m^{-2}\log m)$ 项后，即得 (5) 的一致差。这里按真实超差**次数**计费，没有按网点数乘未定速率的 $\epsilon_m$。

连同第 2 节的损失共丢掉
$$
   O\big(LR_m+Lm^{2-\gamma+\kappa}
                +m^2L^{-1}(1+m^{\zeta/4}\log m)\big)
                 =O(m^{2-\zeta/2}) .
$$
这给出所求 $G_m^*$。在 (7) 中取 $i=N,\ j=n$，由 (5) 左右夹紧，得 (4)。WedgeTransfer (1) 中每一固定外部缺数组的非负势代价因此都为零，其末段证明就给出完整匹配与物理误差。

最后，WingBudget §3 中用来比较的目标网，按当前 $E$ 构造时能量严格大于 $E-\Delta$，因为 $m^{-\gamma}=o(m^{-\kappa})$。用 (4) 代入该文 FirstClean (7) 所在的位置，即源的损失极限不大于目标比较网损失的上界。源端仍有 [FrontCost (3) 的证明](FrontCost.md) 中目标能量为零的积分下界。该式陈述的源能量范围只到一，这里按该文紧接公式后的核对使用。源端已有有界亏损与 $\sigma=O(g^2)$，在 [BulkComparison §2](BulkComparison.md) 中从抽取子列开始用，象限符号及非负性只用这两条。§§3–4 中需要构造的整网仅为目标的 $W_0$，不要求在源能量造整网。其余传播、近墙折返和积分与起始得分的选取无关。因此 (1)–(3) 全部成立。证毕。

**注意。** (4) 使用的是另一个点数的右迹。对原点数的 (2) 只用了闭值。不能据此认定原支撑位置没有右跳。

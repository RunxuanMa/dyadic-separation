# 只给坏夹层的孔尖端口支付大费用

本篇结合 [ChainTransport](ChainTransport.md) 与 [LocalEnvelope](LocalEnvelope.md)。在全局求和中，标号良好的夹层仍用完整横宽测试。只对其余夹层的两端竖力作横向切分。外部用高度包络，接近两孔尖的部分用真实竖力路径。这样能将 [VerticalCone](VerticalCone.md) 中很小的截力用于总水平压力估计。

## 1. 定理

采用 ChainTransport 的几何、孔内排除和非负平衡，$g\asymp1/m$，$\sigma\asymp1/m^2$，$d\le m^{1/40}$。使用 [VerticalCone §1](VerticalCone.md) 的 $(\xi,w)$、$D$ 和截线 $\lambda_m$，暂不要求力归一化。令
$$
       L=\log(2m),\quad l=\log(2L),\quad
       H_*=m^{-4/7}(d L)^{1/7},\quad
       Z=Z(a,\rho)=\sup_{\,||w|-D|\le4\rho}\lambda_m(w)\{|\xi|\le4a\}.
$$
这里 $a$ 只作横半径。先固定任意充分小的 $a>0$，再固定 $0<\rho<c_b a^2$，$c_b$ 充分小。故在 $||w|-D|\le 3\rho,\ |\xi|\ge a/2$ 的区域与孔有固定正间隔。

**定理 1**　对任意固定 $\eta>0$，有
$$
 \boxed{\begin{aligned}
  \sigma B_x
     &\le C_{a,\rho,\eta}\frac{d^3 m^\eta}{m}(Y+M)
          +C(\sqrt d+L)H_*(Z+M)\\
     &\quad + C\sqrt{\frac{d L}{m}}\,
                         \big(\sqrt l\,Z+\sqrt{YZ}\big).
 \end{aligned}}                                                   \tag{1}
$$
第二、三项的常数可以独立于 $a,\rho$，网格大小门槛允许依赖两者。当 $d$ 有界，第一项可用 $C_{a,\rho}L^{3/2}(Y+M)/m$ 代替。这里 $F=\sum |f_i|$，$Y=B_y+F$，$M=m^2\max |f_i|$。实际得分平衡中 $F+M=O(1)$，自应力中 $F=M=0$。

**推论 2**　对于全局最优者，若 $d\le\ell^{\epsilon_*}$，$\epsilon_*$ 如 VerticalCone，则在正则得分平衡有
$$
            B_x=o\left(m^{3/2}\sqrt{d L l}\,(1+B_y)\right).        \tag{2}
$$
在非负自应力时最后因子可以取 $B_y$。事实上，按 VerticalCone 的规则归一化后，先取 $m\to\infty$，(1) 中第一、二项除以 $\sqrt{d L l/m}$ 趋零。取 $\eta$ 足够小即可。再用该文 (3) 得 $\limsup Z\le C_b a^3$，最后取 $a\downarrow0$。子列法给出 (2) 以及对固定紧参数带的一致性。

## 2. 用链排号代替基准高度

用 [ChainBlocks (6)](ChainBlocks.md)，每条最短链 $P$ 上有
$$
        V_P(x)=y_P(x)-\alpha j_P,\qquad \|V_P\|_\infty\le C H_*,
        \quad |V_P(x)-V_P(x')|\le C\sqrt{\sigma|x-x'|} .           \tag{3}
$$
这里 $x$ 是物理横坐标，链步间线性插值。$j_P$ 是同一标号系统的排号。对 $||w|-D|>\rho$ 的链，用 [OuterTransport (1)](OuterTransport.md)，$H=C d/m$，估计它们的 $\sigma\sum r_P$ 至多为 (1) 第一项。$d$ 有界时改用 [ClusterTails (7)](ClusterTails.md)。链高度按 ChainTransport 的公共竖通道取 $z_P$。孔内排除及振幅界保证这批链全部在两尖高度的外侧，远离相应高度至少 $\rho/2$。

其余分成上下两组，每组内依次为相邻最短链，下面只看上组。在每条链上用 $V_P$ 代替 $v_P$ 进行 ChainTransport (4) 的竖平衡测试，体力总费用至多 $C H_* F$，本组不遇上下墙。对相邻 $P,Q$ 写
$$
       G_{PQ}^V=\int V_P\,d\mu_P^+-\int V_Q\,d\mu_Q^- .
$$
未按原文 §§3–4 丢弃的层，其 (7) 中的 $j$ 就是 $j_Q-j_P$，因 (3) 与 (7) 的小误差都不足以混淆相隔 $\alpha$ 的两个数。令 $\zeta_P=z_P-\alpha j_P$，则 $\zeta_Q-\zeta_P=\Delta_{PQ}$。两口总质量之差绝对值至多为开夹层内的体力和，按竖平衡即可。因此由 $G_{PQ}$ 换成 $G_{PQ}^V$ 的总误差至多
$$
                 C H_* F+C(d/m+m\sigma)Y .                       \tag{4}
$$
只在未丢弃的层用这一换算。

对好层 $N\le\eta_1$，仍用全宽 [ChainTransport (11)](ChainTransport.md)，体力系数中可以用 $H_*$ 换掉 $\omega$。为核对这一点，在该文 (8) 的证明中，沿两条斜线回到下端排，端点位移用 (3) 付 $O(H_*)$，两斜向投影绝对差和仍为 $O(\lambda_J+\omega^2)$。由于 $\omega^2\le C/m\le C H_*$，得到 (8) 的相应改进。若以 $z_P$ 作基准，端点变化也只有 $O(H_*)$。故好层的总费用在 (1) 第一、二项内。不在这些层使用横截断。

## 3. 坏层的内侧端口

另取水平非负截断 $\chi$，在 $|\xi|\le a$ 处为一，$|\xi|\ge2a$ 时为零，按物理横坐标计斜率至多 $C/(ma)$。对坏层 $N>\eta_1$ 及原先丢弃的层，将 $G^V$ 的两个端口同时乘 $\chi$，其余的 $1-\chi$ 部分留至第 4 节。

每个端口在 $\chi$ 支撑中有质量至多 $Z$，因各接触在同侧通过一条公共横截线，横移至多一个物理单位。先前丢弃的 $O(\sqrt d+L)$ 层以及最上、最下未配对的两个口，在这里按 (3) 直接付 $C(\sqrt d+L)H_* Z$。

对未丢弃的坏层，使用 ChainTransport §7 的实际竖力路径。端点在体力上的路径按 $C H_*$ 乘相应体力计费。其余路径只留至少一个端点在截断支撑内的那些，总质量至多 $2Z$。从下端横坐标 $x$ 到上端 $x'$ 时，按 [LayerSum (2)](LayerSum.md) 和 (3)，
$$
 \begin{aligned}
     \chi(x)V_P(x)-\chi(x')V_Q(x')
       &\le C\sqrt{\sigma h l(1+N)}+
              C(|\Delta_{PQ}|+\sigma+m^{-3})\\
       &\quad+C\sqrt{\sigma|x-x'|}.
 \end{aligned}                                                    \tag{5}
$$
确实截断差额至多为 $C H_* |x-x'|/(ma)$。因 $H_* / (a\sqrt{m\sigma})\to0$，对每个先固定的 $a$ 都能以最后一项的同一个常数吸收。前两项只需 $\chi\le1$。

在 (5) 的第一项用端口质量 $2Z$。最后一项用 Cauchy 及 ChainTransport (16) 给出的**所有路径**的横向路程上界，得
$$
                C\sqrt{\sigma h(1+N)YZ}.
$$
这里仍出现 $Y$，不能把开夹层中途的横流都看成来自两个局部端口。按 $1+N\le C N$ 和 LayerSum (1)，总费用至多为 (1) 末项，加 (4) 已允许的费用。

## 4. 外侧端口的标量测试

选一组平方和分割，使 $1-\chi=\sum_\gamma\chi_\gamma^2$，每个 $\chi_\gamma$ 支撑于 [LocalEnvelope](LocalEnvelope.md) 核心区间中，横向斜率 $O_{a,\rho}(1/m)$。先将 $|\xi|\ge a$ 处用有限个横宽与 $a m$ 同阶的区间覆盖，工作区仍有 $|\xi|\ge a/2$，必要时翻转至较近的竖墙。检验高度 $|w-D|\le2\rho$，因 $\rho\ll a$，全排数满足该文的宽高要求。可选光滑分割后归一化平方和，中央函数取为 $\chi$ 的平方根。以下固定一个外侧块，记 $\varphi=\chi_\gamma$，常数可依赖 $a,\rho$。

**例外端口。** 由 [ThinDisks (1)](ThinDisks.md)，在稍大块内除总物理半径 $B=C_\theta d m^\theta$ 的圆盘，有完整实际标号且 $|u|\le A=C d/m$，其中 $0<\theta<\min(\eta/4,1/40)$。把圆盘向高度轴投影，留出定宽缓冲，改成排号区间。所有链在块内，即使遇圆盘，均有
$$
                         |V_P|\le C(A+\sqrt{\sigma B}).           \tag{6}
$$
沿链横移至多 $O(B)$ 即能回到无例外点，再用 (3) 即可。凡 $[j_P,j_Q]$ 碰到例外排的层至多 $O(B)$ 个，因排号间隔内部不交。这些层的本块端口、未配对口及第 3 节另行丢弃的层，共付
$$
               C(B+\sqrt d+L)(A+\sqrt{\sigma B})Y ,
$$
在 (1) 第一项内。当 $d$ 有界，改用 ClusterTails (1) 的 $B=C L,\ A=C/m$，费用为 $C L^{3/2}Y/m$。

**干净端口。** 剩下的坏层各自两排之间，在本外侧块中有完整标号。对每段相继无例外排使用 LocalEnvelope §§2–3 的构造，标记工作区内所有横步都接触的排。链排必被标记。这里 $m A$ 可以增长，说明需要改变的常数。

设第 $s$ 段的格邻平方差和为 $Q_s$，可计入定宽缓冲。则
$$
    \sum_s Q_s\le C m A^2,\qquad
    A_s'=C(A+Q_s),\qquad
    \sum_s A_s'\le C(B A+m A^2),\qquad
    \max_s A_s'\le C d^2/m .                                    \tag{7}
$$
第一式将整个实际标号矩形只去掉圆盘及定宽缓冲，应用 [BoundarySquares (1)](BoundarySquares.md)，总边界长度 $O(m+B)$，相邻段的缓冲重数有界。LocalEnvelope (3) 的横移均值变差至多 $C(A+Q_s)$，故该文 (4) 构造的平移序列 $s_j$ 在本段的变差至多 $A_s'$，包络 $W$ 有 $|W|\le C A_s'$ 且 $\sum_{\rm hor}|\Delta W|\le C m A_s'$。这里的 $s_j$ 为排平移量，与区段编号 $s$ 无关。整个构造不要求这些排的 $U$ 为零。

在每个待计的开夹层 $P,Q$ 中用 $\varphi^2(W-s_{j_P})$ 测试竖平衡。为清楚起见，把从端链到夹层内的边也放到差分和中，这时端链上的测试值取同一公式。下端恰为 $\varphi^2 V_P$，上端为 $\varphi^2(V_Q+s_{j_Q}-s_{j_P})$。记 $D_e$ 为测试函数沿边的增量，$d_{e,y}$ 按同一方向取。则两个外侧端口的贡献满足
$$
  \int\varphi^2 V_P\,d\mu_P^+-\int\varphi^2 V_Q\,d\mu_Q^-
       \ \le\ (s_{j_Q}-s_{j_P})Y+
           C A_s'\sum_{\rm open}|f_i|-
                      \sum_{\rm open\ and\ ports}l_e d_{e,y}D_e . \tag{8}
$$
这是逐点相消，端链本身的横步不计入差分和。两端链之间无直接接触，因保留层有 $j_Q-j_P\ge2$ 且标号正确。切口附近的支撑留有定宽缓冲，实际斜边只跨一排。即使本层在别处不具标号，也不影响这份测试。

各端口平移之差在本段总共至多 $A_s'$。估计最后的负差分和时，向上斜步的包络项非负，截断变化项每段至多 $C A_s'Y$。非满接触排的水平边荷载至多 $CY$，$|d_{e,y}|\le2A$，由水平总变差界及截断斜率，这些边的费用至多 $C m A A_s'Y$。满接触排的水平边上 $\Delta W=d_{e,y}$，平方主项吸收交叉项后，所有段的余项至多
$$
                        C(\max_s A_s')^2(B_x+Y)/m.
$$
这些正是 LocalEnvelope §4 的测试，差分之和只在部分开夹层及端口上取，各层内部不交。水平总变差及竖截面流量都只需对原矩形计一次。合计 (7)–(8) 得
$$
       C(1+m A)(B A+m A^2)(Y+M)+ C d^4(B_x+Y)/m^3 .
$$
第一项有 (1) 第一项的界，包括有界 $d$ 的改进版本。第二项含 $B_x$ 的部分因 $d^4=o(m)$ 可吸收。

## 5. 合并

按上述平方和分割把外侧端口相加，再合并第 2–3 节。每一条最短链的弯曲功至少为 $2\sigma r_P$，未列入的水平压力至多 $F+\ell Y$，见 [IntegerPaths (1)](IntegerPaths.md)。吸收上节的小量即证 (1)。$\square$

**为何要先配对。** 假如每个大误差夹层都直接用两条链在外部的振幅，单个 $O(1/m)$ 的费用可能重复 $\sqrt m$ 次。式 (8) 在同一完整外部按相邻链排相消，只付一份包络的平移变差。另一方面，若先将所有夹层逐一横向截断，完整横宽的好层也会多出水平反力交叉项。本证明只在坏层作切分。

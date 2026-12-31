# 超出两端横移的水平荷载不能从墙内长出

本篇在 [WingRelay](WingRelay.md) 的整带上作一个按排选择的测试。取任意水平阈值 $C$，对每条真实竖力路径，把横移超过阈值的排分段。一般会有任意多次进出；直接把每次误差乘以排数会丢掉结论。这里在横向只向右取平均，利用斜向投影单调控制平均值随路径的总变差。这个平均专门选成几何级数，因为水平力的分部求和可以保留一个有利符号。

## 1. 条件与结论

用 [TwoTails §1](TwoTails.md) 的格、翼、力和上下两口，固定 $|t|<D$，$x$ 从墙向内，$x_t<L$，带宽尺度 $r_m\downarrow0$，$m r_m\to\infty$。用 [WingTraces §2](WingTraces.md) 的选带和配对。假定本翼截力 $\Lambda$ 在 $[0,L]$ 绝对连续，密度 $\rho$。这里只在已选子列上工作。以下结论适用于任意固定 $G=\lim mg>0$。仍取 $\beta=G/\sqrt3$。

在 $[0,L]$ 的稍大工作矩形有全部格位，实际位移为 $g(su_i,v_i)$，$s=\sqrt3$。对 $x\in[0,L]$，记
$$
 \Omega_m(x,h)=\max_j
    \operatorname{osc}\{u_i:i\text{ 在排 }j,\ |x_i-x|\le h\}.
$$
$j$ 只取当前带内，$x_i$ 为参考横坐标，空集的振幅取零。设有
$$
  h_m\downarrow0,\qquad r_m=o(h_m),\qquad
                    \int_0^L\Omega_m(x,h_m)\,dx\longrightarrow0.   \tag{1}
$$
要求的是逐排振幅的最大值。允许任意有限多个固定排各有跳点。在所有排的跳点位置一起扫过正长度的横段时，(1) 可能失效。

取横边从左向右，令 $\mathcal N_m$ 在每一条横接触的参考格区间内给 $dx$ 密度 $mg\,l_f$，另带标记 $z=u_i$，$i$ 为左端。计所有排，端头取带内，忽略宽度趋零的端误差。取弱极限
$$
           \mathcal N(dx,dz)=dx\,\nu_x(dz),\qquad
                            \nu_x(\mathbb R)=q(x).
$$
存在这种分解，由竖截力界给共同有界的横密度和标记界。对 [RowMoment](RowMoment.md) 的可列排极限，有
$$
                  \sum_j q_j(x)\delta_{U_j(x)}\le\nu_x            \tag{2}
$$
几乎处处，先取任意有限组用强收敛，再取可列和。允许余下的许多轻排有非零总荷载。

**定理 1。** 设 (1) 成立，则对几乎所有 $x\in(0,L)$，
$$
                  \operatorname{supp}\nu_x\subset
                  (-\infty,\max(U^-(x),U^+(x))].                 \tag{3}
$$
这只在有荷载的位置限制横移。结论不要求给定排的宏观极限非负非减。

## 2. 向右平均及横向测试

取 $0<b<L$，$C\ge0$ 且在 $[0,b)$ 有 $U^-,U^+\le C$ 几乎处处。取非负光滑测试函数 $\phi$ 支撑在 $(-\infty,b)$ 的紧子集，允许在墙上非零。我们证明把下式延拓至墙左为零后
$$
 \begin{split}
  \Psi(x)&=\frac{1}{2\beta}\int (z-C)_+^2\,\nu_x(dz),\\
  \Psi'&\le 8\beta J\Psi \qquad\text{在 }(-\infty,b)
                                    \text{ 上按分布}.              \tag{4}
 \end{split}
$$
$J=V^+-V^-\ge0$，在左边延拓为零。

取 $r_m\ll\delta_m\ll h_m$，这里两比值都趋零，例如几何平均。置 $\epsilon=1/(m\delta_m)$。在每一排用步长 $1/m$ 向右，记
$$
 R_i=\epsilon\sum_{k\ge0}(1-\epsilon)^k u_{i+k},\quad
 \bar v_i=\epsilon\sum_{k\ge0}(1-\epsilon)^k v_{i+k},\quad
 H_i=(R_i-C)_+,\quad
 K_i=(u_i-C)H_i-H_i^2/2 .
$$
下标 $i+k$ 在此式按整横步。稍大矩形以外填零，截得整齐，只在最右端少至多一排错位的半步。取 $B$ 统一控制场和各测试常数所需的原读数。以下常数不随 $m$ 变。

若 $i'$ 是右邻，则 $R_{i'}-R_i=\epsilon(R_i-u_i)/(1-\epsilon)$。从 $R_i$ 到 $R_{i'}$，相对 $u_i$ 越走越远且不换侧。故有
$$
                   K_{i'}-K_i\le H_{i'}(u_{i'}-u_i).              \tag{5}
$$
确实 $z\mapsto (u_i-C)(z-C)_+-(z-C)_+^2/2$ 在上述移动中不增。横邻的 $H,\bar v$ 各只变 $O(\epsilon)$。在墙之前用单侧平均，未要求短排在墙上有点。

在实际平衡上逐点测试
$$
                   \phi(x_i)(s K_i,H_i v_i).                      \tag{6}
$$
竖墙上实际墙点只能是墙列，$u_i=0$，故其外力项非正。体力和远竖口项为 $o(1)$。内部横边的合计贡献至多
$$
           \sum_f \frac{s}{m}l_f K_i\phi'(x_i)
           +\sum_f\phi(x_i) H_{i'}\frac g2 l_f|\Delta W|^2+o(1).
                                                                    \tag{7}
$$
这里真实边向 $d_f$ 取向右，$d_{f,x}=1+O(g^2)>0$，$|d_{f,y}|=O(g)$。用 (5) 及 $d_f\cdot\Delta W=g|\Delta W|^2/2$。更换 $H$ 的误差乘 $O(\epsilon)\sum l_f|d_{f,y}|=o(1)$，因横荷载总和为 $O(m)$，其余为光滑测试的单步误差。

在同一排内，$R_i-u_i$ 的绝对值不超过该处半径 $h_m/2$ 的振幅加 $C_0\exp(-h_m/(3\delta_m))$。由 (1) 及共同横密度上界，(7) 第一项趋于 $\int\phi'\Psi$。在端格胞可能取左端值，以半径 $h_m$ 即可。第二项趋于
$$
                     \int\phi\sum_j (U_j-C)_+\,p_j\,dx ,          \tag{8}
$$
用 [RowMoment §3](RowMoment.md) 的强收敛、弱极限及 [WingRelay §2](WingRelay.md) 的轻排截断。$\phi$ 使用实际或参考横坐标只在所述有限格步比较中按参考号取值。

## 3. 沿路总变差

将内部斜步和上下两口的贡献按竖流路径相加。除去体力及竖口端的路径质量趋零。本节给出的总变差界也控制这些路径的遗漏。若带内向上斜步从 $i$ 到 $k$，则
$$
             |R_k-R_i|\le\bar v_k-\bar v_i+O(g+\epsilon).          \tag{9}
$$
沿该步方向在所有向右移位上平均实际投影不等式。另一方向只差一个横步的配对，平移一次几何权重的总变差是 $O(\epsilon)$，左端或右端多余一格的权重至多 $\epsilon$。真实单步投影不利项为 $O(g)$。这证明 (9)，包括起点或终点在墙列时。

一条路只走 $O(mr_m)$ 个斜步。令 $N$ 为横步数，$H_{\rm 路}=\sum_{\rm 横}|\Delta v|$。由 (9) 望远镜相加，其上 $H_i$ 的总变差至多
$$
              C_0(1+m r_m(g+\epsilon)+\epsilon N).                \tag{10}
$$
通过横步时两种平均均只变 $O(\epsilon)$。有 $\int N\,d\mathfrak p_m=O(1)$，$H_{\rm 路}$ 一致可积，见 [CentralCut (5)–(6)](CentralCut.md)。尤其 (10) 允许固定 $K_0$ 暂时只对 $N\le K_0$ 的路径计算，最后再令 $K_0\to\infty$。

把每排经过的 $H_i$ 换成该路在本排第一个站点的值 $H_j^{\rm 路}$，用于此排两端的斜力读数。误差按路至多 $C_0\epsilon N$。将 $\phi$ 共同提出为配对位置 $x$ 的值，误差积分为 $o(1)$。详细地，斜步竖分力取一时横分力是 $\varepsilon/s+O(g)$，$\varepsilon$ 为横号。每条内部斜步两端 $v+\varepsilon u$ 读数只差 $O(g)$。若 (6) 中另一个因子 $H_i$ 在斜步两端相等，则两端投影差为 $O(g)$，一般则多 $O(|\Delta H|)$。所以斜项合计的绝对值逐路可用 (10) 的右边控制，另计 $\phi$ 每步 $O(1/m)$ 的变化。对固定 $N\le K_0$ 横坐标偏离配对位置至多 $C(r_m+K_0/m)$。由此可以提出 $\phi$，未配及长路用总变差界处理。

## 4. 阈值分段和两端投影

暂固定 $N\le K_0$，沿路逐排对 $z>0$ 标记 $H_j^{\rm 路}>z$ 的排。写 $c=C+z$。这正是 $R_i>c$ 的排，$i$ 取入排点。按
$$
           (sK_i,H_i v_i)=\int_0^{H_i}(s(u_i-C-z),v_i)\,dz
$$
分解 (6)。每段连续标记排，取入、出两条斜向力的内侧端点，读
$$
 T_i(\varepsilon)=v_i+\varepsilon(u_i-c),\qquad
 D_{\rm 段}=T_{\rm 出}(\varepsilon_{\rm 出})
                                      -T_{\rm 入}(\varepsilon_{\rm 入}).
$$
于是全部斜力贡献为 $-\phi(x)\int\sum D_{\rm 段}\,dz$，按路积分，至多差前述误差及每条斜步 $O(g)$。标记段数对 $dz$ 的积分由 (10) 加两端常数控制，因每个新段的开始消耗一个正增量或首排的读数。以下不要求固定一层 $z$ 上的段数有界。

定义逐路误差 $\omega_m$ 为下列量之和。

* $\Omega_m(x,h_m)$ 加 $C_0\exp(-h_m/(3\delta_m))$。
* 下上两口实际横移超过 $C$ 的正部。只在 $\phi$ 的支撑上需要。
* $r_m+K_0/m$。

对 $\Lambda=\rho\,dx$ 上的配对，这个误差的积分趋零。第一项用 (1)、有界性及 $\rho\in L^1$，第二项用 WingTraces (4) 和 $U^\pm\le C$。可先不计 $x$ 到墙或右端不足 $\eta$ 的路径，固定 $\eta>0$ 后再令 $\eta\downarrow0$，这些路径的总量趋零，(10) 允许略去它们。在所留路径上，任何一条从一个所用站点到另一站点的纯斜路及其循环移位，都在 $|x'-x|\le h_m$ 内且有完整匹配。

对一段标记排，设它在路上有横步 $f$，低端读 $u_f$，横步增高和为 $H_{\rm 段}$。没有横步时均取零。我们断言
$$
    D_{\rm 段}\ \ge\
        H_{\rm 段}-2\sum_{f\ {\rm 在段内}}|u_f-c|
                       -C_1(1+N_{\rm 段})\omega_m .              \tag{11}
$$
在入射斜步的内端 $u-c\ge-O(\omega_m)$，若有外端在带内，那里 $u-c\le O(\omega_m)$。故当入射号为负，使用内端；当入射号为正，使用带内的未标记前一点。后一种若起于原下口，仍使用内端，该处 $u-c\le\omega_m$。跨一条实际斜接触，$T$ 只变 $O(g)$，所以用这样选出的 $a$ 有
$$
                  T_{\rm 入}\le v_a-|u_a-c|+O(\omega_m).
$$
在出射斜步，正号用内端，负号用未标记后一点，若到达原上口同理改取内端，得
$T_{\rm 出}\ge v_b+|u_b-c|-O(\omega_m)$。标记检查用的是入排读数，而出排站点仍在同一横邻域内，误差已包括。

在 $a$ 至 $b$ 之间，每个不带横步的段落从 $i$ 到 $k$，用 [CyclicCone (1)](CyclicCone.md) 得
$$
                v_k-v_i\ge -|u_k-u_i|-O(\omega_m).
$$
中间项按排振幅平均至多 $2\Omega_m$，二次项除以 $g$ 后至多 $C m r_m g$。零长度也成立。用 $|u_k-u_i|\le|u_k-c|+|u_i-c|$，两端抵消，横接触只改变 $u$ 达 $O(g)$，得 (11)。

## 5. 闭合

(11) 的误差对 $z$ 和路径的积分为 $o(1)$，用 (10) 及 $N\le K_0$。每条横步的首项和代价项分别积成
$$
       (u_f-C)_+|\Delta v|,\qquad (u_f-C)_+^2
$$
至多差 $O_{K_0}(\omega_m)$，因为积分上端是本排的 $H_j^{\rm 路}$，它与 $(u_f-C)_+$ 只差 $O(\omega_m)$。首项撤去 $K_0$ 时用 $H_{\rm 路}$ 的一致可积性。代价项要作**上界**，不要求 $N$ 一致可积。将保留路径的代价放大到全部横步，逐步用竖流量 $g l_f|\Delta v|$，轻排上这些质量的和为 $O(\sqrt\tau)$，见 CentralCut (6)。故由 RowMoment (3) 及强收敛，斜力贡献的上极限至多为
$$
       -2\int\phi\sum_j (U_j-C)_+p_j
             +\int\phi\sum_j q_j a_j (U_j-C)_+^2 .
$$
这里先对固定的截断读有限个排的极限，再去阈值。与 (7)–(8) 相加，用平衡和墙项非正，得
$$
  \langle \Psi',\phi\rangle\le
    \int\phi\left(
        -\sum_j (U_j-C)_+p_j+\sum_j q_j a_j(U_j-C)_+^2
               \right)\le 8\beta\int\phi J\Psi .
$$
末步由 (2) 和 $\sum_j a_j\le4J$。这给 (4)。

$\Psi$ 非负有界，乘上 $\exp(-8\beta\int_0^x J)$ 后按分布不增，因在墙左为零，故在 $(0,b)$ 也为零。这里可以把 (4) 先写成导数为局部有限测度加可积函数，再用一维乘积公式。对有理 $b\in(0,L)$ 取 $C=\max(U^-(b-),U^+(b-))$，两迹非负非减，故对几乎每一点再令 $b$ 从右趋近，得 (3)。$\square$

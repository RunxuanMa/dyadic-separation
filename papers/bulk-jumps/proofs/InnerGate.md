# 每个点数的高压选择只剩两个小矩形

这里保留 [PowerLayers](PowerLayers.md) 的逐点首单位。若上墙力不足以解释高压，则给水平压力供功的相邻贯穿链必须同时满足三种条件。它们在高度上接近孔尖，在横向上由小矩形内的端口供功，还要在完整接触图上通过 [SeparatedBands](SeparatedBands.md) 中的几何障碍检验。最后一个检验用整条夹层，尚未把障碍分量本身定位到小矩形内。

## 1. 参数与结论

用 [EighthCut §1](EighthCut.md) 的固定小正孔紧带，$0<c_0\le mg\le C_0,\ 1.28\le E\le1.31$，闭值或右迹全局最优者，亏损 $d\le D_0$，密墙水平。对实际非负平衡，不加力偶，记
$$
 \begin{gathered}
   X=B_x+F,\quad Y=B_y+F,\quad P_*=X/m^2,\quad
   M=m^2\max_i|f_i|,\quad F=\sum|f_i|,\\
   d_*=.889,\qquad \beta=.055,\qquad \lambda=.127,\qquad
   L=\log(2m),\quad l=\log(2L),\quad H_*=m^{-4/7}L^{1/7}.
 \end{gathered}
$$
取 $a_0=m^{-\lambda},\ 4\rho_0=c_* a_0^2$，$c_*>0$ 为 [ClampedCuts](ClampedCuts.md) 允许的充分小常数。$w=(y-1/2)/\sqrt3,\ \xi=x-1/2$ 用单位方形位置，$w=\pm D$ 为当前孔的两尖。令 $Z_0$ 为在 $||w|-D|\le4\rho_0$ 内，$|\xi|\le4a_0$ 横段上的实际竖截力上确界。取 [ExteriorMesh](ExteriorMesh.md) 的 $\chi_0$，在 $|\xi|\le a_0$ 为一，在 $|\xi|\ge2a_0$ 为零。记 $G_{\chi_0}^V$ 为 [ColumnCollapse](ColumnCollapse.md) 的带符号端口功。高度组用 [ChainTransport](ChainTransport.md) 的同一通道。

**定理 1**　设
$$
         P_*>0,\qquad M\le m^{d_*}P_*,
                    \qquad Y\le m^{1-\beta}P_* .                 \tag{1}
$$
常数倍放宽 (1) 也可以。对充分大的 $m$，
$$
   \boxed{\quad c\sqrt{m/(L l)}\, P_*\le Z_0
                         \le C L m^{.508}P_* .\quad}               \tag{2}
$$
固定 $0<\chi<.111$，取 [SeparatedBands §1](SeparatedBands.md) 的嵌套障碍定义，$R_i=m^\chi e_i$。在 $||w_P|-D|,||w_Q|-D|\le\rho_0$ 的同侧链中，有一族 $\mathcal A$ 两两不共点的闭带，皆为 ChainTransport §§3–4 保留的坏层且有该障碍。每带都有 $G_{\chi_0}^V>0$ 及 [WorkRoutes 定理 1](WorkRoutes.md) 至少 $cP_*/m$ 的传功。若 $h$ 是排号差，$N$ 是该坏层的几何费用，则
$$
 \boxed{\begin{gathered}
      \sum_{\mathcal A} G_{\chi_0}^V\ \ge cP_*,
        \qquad |\mathcal A|\ \ge c\,m^{4/7-.508} L^{-8/7},\\
       c\,m^{.492}/(L\sqrt l)\le\sum_{\mathcal A}\sqrt{hN}
                                      \le C\sqrt{mL}.
 \end{gathered}}                                                   \tag{3}
$$
$\sum_{\mathcal A}\sqrt{hN}$ 的两个幂相差 $.008=1/125$。这里的 $N$ 是非负几何测度的局部质量，可包括缺陷、格误差及反射部分，不是接触边数。

**逐点多窗推论。** 在 PowerLayers 定理 1 中可取 $.111<\nu<\xi_{\rm win}<1/9$。固定 $0<\omega<\nu-.055$。在各窗首单位中，考虑存在全局最优者、合格定向和真实得分平衡，其 $B_y\le m^\omega$，但上面的 (2)–(3) 连同传功或障碍条件有一项不满足的正则点。对每个充分大的点数，这部分归一化连续损失在全部所选网格上之和至多 $C n^{-(\xi_{\rm win}-\nu)/2}$。

事实上 $p=B_x+B_y-F_n/n^2$，故 $p>m^{1+\nu}$ 时此类小上墙力平衡有 $P_*\gtrsim m^{-1+\nu}$，且 $F+M=O(1)$，从而 (1) 成立。只须用 PowerLayers (1) 估计其余正则点。于是若 $J(n)\le B$，同一批至少 $|\mathcal M_n|-B$ 个无跳窗在共同相对损失层上必须同时有大上墙反力或 (2)–(3)，例外层的总长度至多为上述幂次。和 [CommonLayers](CommonLayers.md) 一样只用开窗内部。不同窗口不要求共享构型。

## 2. 从全部链到中间环带

按 [FirstUnit §§2–3](FirstUnit.md) 及 [ShellPressure §§2–3](ShellPressure.md) 的分组。以下核对改动。取
$$
        \zeta=10^{-5},\qquad \kappa=\zeta/10,\qquad
        a_i=2^i a_0,\qquad a_J\le m^{-\zeta}<2a_J,
        \qquad 4\rho_i=c_* a_i^2 .
$$
$J$ 在此仅作尺度下标。最短贯穿链计全，包括零荷载的接触。按各高度组内的链竖平衡求和。因 $B_x\le\sum r_P+F+\ell Y$ 及 $\sigma\asymp m^{-2}$，需由端口供应至少 $cP_*$ 的功。最外高度及最外横段 $1-\chi_J$ 费用 $O_\zeta(m^{-1+7\zeta}Y)+o(P_*)=o(P_*)$，只用最外尺度，见 ShellPressure (5)。各组内所有好层照 FirstUnit §2 用全宽测试，除体力外合计 $O(Y/m)$。整宽好层和链的体力按 ShellPressure (6) 和 FirstUnit 的逐列估计合计至多
$$
               C M(H_* a_0^3+L^2/m)=o(P_*).
$$
这里 $-4/7+d_*-3\lambda<0$，且 $m\rho_0\gg1$。以上不使用旧的最内层吸收。

夹层中原先丢弃的和分组所余的端口共 $O(L)$ 个单口。其余待计夹层有 $N$ 下界为正常数，按 [LayerSum (1)](LayerSum.md) 有
$$
       \sum_{\rm bad}\sqrt h\le C\sum_{\rm bad}\sqrt{hN}
                                          \le C\sqrt{mL}.         \tag{4}
$$
排号差与物理层高同阶。对第 $i\ge1$ 组，尚有一个计数界
$$
           \#\{\text{该组保留的坏层}\}\le C L a_i^{-2}.            \tag{5}
$$
确实此组离尖高度可比 $ma_i^2$，每层的扩大区域全部离孔至少 $cma_i^2$，按所留条件 $r>K h$。按 $h$ 分二进层，每个高度只计有界次。用 ChainTransport (5) 及 $N$ 下界即得。整个第一组不使用 (5)。

由 ClampedCuts (2) 和 $7\lambda=d_*,\ \lambda<1/7$ 得 (2) 上界。最内单口合计 $O(L H_* Z_0)=o(P_*)$。下文分两类估计余项，以证它们在所有 $i\ge1$ 合计至多 $o(P_*)$。

1. 第 $i$ 组的 $\chi_i$，下称高组。
2. 第 $0,\ldots,i-1$ 组的 $\chi_i-\chi_{i-1}$，下称低组。

每项包括相应单口，各坏对可以任取子族。以下在每个横块、每种分法中也可任取子族。因而同样控制逐项正部之和，并不依赖负项对消。

## 3. 横块与截力

在当前尺度写 $a=a_i=m^{-z}$，$\zeta\le z\le.127$。选
$$
 b=m^{-w_0},\quad u=w_0-z,\qquad
 w_0=\begin{cases}
 z &\text{高组},\\
 \min(2z-\zeta/2,\ .14,\ .254-z)&\text{低组}.
 \end{cases}                                                       \tag{6}
$$
$w_0$ 是指数，和纵坐标 $w$ 无关。取 $U=c_1mb,\ R=Cma^2$，$c_1$ 固定充分小。按 FirstUnit §3 分成 $O(m^u)$ 个有界重叠工作块，$R\le U/10$。横截断均可取非负 Lipschitz 函数的平方。具体是按步长 $U/10$ 排列余弦平方帽，在相邻中心间两帽和为一。乘 $\chi_i$ 或 $\chi_i-\chi_{i-1}$ 后仍有平方根斜率 $O(1/U)$，后者在两段过渡区分别为正弦或余弦的平方，支撑只在 $a_i/2\le|\xi|\le2a_i$。每个支撑连同缓冲放入对应的核心 $[3U/2,2U]$，工作区为 $[0,8U]$ 的平移。高组按高度、低组按离中轴横距，各工作区仍离孔至少 $c a^2$。低组的排带底界只需到尖高以下 $O(1/m)$，由有界亏损的内孔排除。

高组用 [SinglePort (3)](SinglePort.md)，低组用 [WiderStart (1)](WiderStart.md)。得每一块的横截力加体力上界
$$
                  Z'\le C L m^k P_*,\qquad k=d_*-2z-w_0 .         \tag{7}
$$
高组 $4z\le k$，低组 $(3z+5w_0)/2\le k$，两者都有 $a^2/b\le m^{-\zeta/2}$。用 (1) 即可。

同 [FirstUnit (7)](FirstUnit.md)，以 $j$ 标当前尺度横块，$B_j$ 计遇该块的盘半径再加一，$S_j,Q_j$ 为盘外格邻位移差的一阶和、平方和，$T_j=B_j A+Q_j,\ D_j=S_j+B_j^2 A$。有
$$
 \begin{gathered}
 A=C m^{-1+4z},\qquad
 \sum B_j\le C m^{2z+\kappa},\quad
 \sum (S_j+D_j)\le C L m^{2z},\\
             \sum(Q_j+T_j)\le C L m^{-1+6z+\kappa}.                \tag{8}
 \end{gathered}
$$
$A$ 是盘外位移上界。$B_j^2=o(R),\ \sigma B_j=O(A^2),\ UA\gtrsim1,\ Q_j=o(1)$。由 $4z+w_0<1$ 还有 $(m Q_j)^{2/3}=o(U)$，这里 $Q_j\le C L m^{-1+6z}$。由 $w_0\le.14<1/7$ 得 $H_*^2=O(U\sigma)$。使用下尖时把格子同时反射，或采用该处 $O(g)$ 的共同高度平移，所有上界不变。

## 4. 各项幂次

以下列相对于 $P_*$ 的指数，暂去掉固定次对数及至多 $m^{3\kappa}$。两个根号列**平方后**的指数。记
$$
             j_*=\min(-1+4z,-4/7),\qquad
             t=.105,\quad \gamma=.51 .
$$
单口用链上 $\min(A,CH_*)$，若遇盘按 [SlidingPorts (2)](SlidingPorts.md) 沿链横移。根号统一用 [MarkedWork (1)](MarkedWork.md) 的实际平方功。对 $\sum_j\sqrt{\sigma R Y (T_j Z'+A^2 X/U)}$，首项用 Cauchy 和 (8)，末项直接乘块数。故三项依次为
$$
          j_*+u+k,\qquad -2+4z+u+1-\beta+k,\qquad
                                  -2+7z+3u+1-\beta .              \tag{9}
$$

**直接段。** 高组 $z\le.02$ 或低组 $z\le.055$ 用 SlidingPorts 和 MarkedWork，明项 $T_j Z'$ 给
$$
                           -1+6z+k .                               \tag{10}
$$
这里 $8z+w_0<1$，故有该版所需的 $A^2=O(U\sigma)$。以下只计其余段。

**分层段。** 高组的全部坏对用 [ColumnCollapse](ColumnCollapse.md) 和 [SparseGaps](SparseGaps.md)。低组中，逐块按下列次序分。

* 对全工作区及缓冲都干净且 $h\le m^t$ 的层用 [SignedShort (1)](SignedShort.md)，$R_s\le C m^{(1+t)/2}\sqrt L$ 由 (4)。除已由单口同阶界计入的振幅外，另收
$$
       -1+2z+w_0+t+k,\quad -1-2z+u+k,\quad
                        -2+8z+(1+t)/2+w_0+u-\beta .               \tag{11}
$$
  此处 SignedShort 第一项写的是 $A$。开部体力若只用 $A$，会在靠内尺度多付。故对**实际体力**求和直接用 [ReverseHeights (1)](ReverseHeights.md)，合计 $C M/m$ 乘有界重叠次数。斜步截断项按 SignedShort 证明中的 $R_s A Z/U$ 逐块计，故只需 $A R_s/U\lesssim\min(A,H_*)$。这是因为 $-1+4z+(1+t)/2-1+w_0\le-4/7$ 且 $R_s/U=o(1)$。不把开部位移的上确界擅自改成链的上确界。
* 其余均用 ColumnCollapse。在 $.055\le z\le.071$ 时，对其中干净且 $h\le m^\gamma$ 的层改用 [DoubleTurns (2)](DoubleTurns.md) 估计 $e_{pq}$。有 $h H_*=o(1)$。除公共的 $S/U$ 外，(4) 及 (8) 给
$$
       -2+3\gamma/2+1/2+u+k,\qquad
                       -2+12z+k,\qquad -1+6z-t+k .                \tag{12}
$$
* 其余高度误差统一用 SparseGaps，包括所有受盘影响的闭层。

在 ColumnCollapse 和 SparseGaps 中，除振幅 (9) 和下段另计的最小值项外，所需幂为
$$
   -1+3z+k,\quad -1+2z+w_0+k,\quad
      -4/3+16z/3+k,\quad j_*+u+k,\quad -1-2z+u+k .               \tag{13}
$$
依次为 $B_j^{3/2}/m,\ D_j/U,\ m^{-2/3}B_j^{4/3} A^{2/3}$，两界侧边和 $R\sigma$，均已求和并乘截力。侧边用每块 $\sum\sqrt h\le C\sqrt{mL}$ 和 SparseGaps 的 $A_0$，由 $-1+2z+w_0\le j_*$ 知 $A_0\le C L m^{j_*}$。

对 SparseGaps 最小值项，低组 $.071\le z\le.114$ 直接用线性项，指数
$$
                          -3/4+2z+k .                             \tag{14}
$$
其他段的夹层数**按出现的块累加**后至多 $C L m^s$，其中
$$
       s=\begin{cases}
         2z &\text{高组},\\
         (1-\gamma)/2+u &\text{低组双转段},\\
         (1-t)/2+u &\text{低组 } z\ge.114 .
       \end{cases}
$$
高组用 (5)，其余用 (4)，另加的受盘影响的夹层数至多 $C\sum B_j$，指数 $2z+\kappa\le s+\kappa$。Hölder 和 (8) 给
$$
                          -8/9+8z/9+5s/9+k .                      \tag{15}
$$
在分界处任取适用的一侧。

(9)–(15) 各项都至多 $-1/2000$。将 $z$ 在 $.02,.055,(.14+\zeta/2)/2,.071,3/28,.114$ 处分段，每一段只须检验仿射式两端，见[有理数证书](../certificates/inner_gate.py)。最大值是低组 (10) 的 $-199/200000$。于是所有中间环带的正贡献合计为 $o(P_*)$。

## 5. 最内端口与接触图同时选择

§§2–4 给出第一组保留坏对 $\sum G_{\chi_0}^V\ge cP_*$，并且对任意子族，$\sum(G_1^V-G_{\chi_0}^V)\le o(P_*)$，因 $1-\chi_0$ 可作上述分割。为得到整带的正功，还需反向检查。回到 §2 全宽合计，将所有**不在第一组**的端口先用中间环带及最外部上界支付，第一组保留坏对**整宽不切**。第一组单口照旧拆开计。于是
$$
             \sum_{\text{第一组保留坏对}} G_1^V\ge cP_* .
$$
另一方面对任意子族的上界可特别取 $G_1^V>G_{\chi_0}^V$ 的全体，故
$$
              \sum (G_1^V-G_{\chi_0}^V)_+=o(P_*) .                \tag{16}
$$
这个方向足以把整带的正功传给最内端口。

去掉开带有贴墙点 $e_i>m^{-1/2}$ 的层，在固定墙区用 MovingDisks，至多 $O_\kappa(m^\kappa)$ 层，每项 $|G_{\chi_0}^V|\le C H_* Z_0$，故用 (16) 和 (2) 上界知所去整宽正功为 $o(P_*)$。按 SeparatedBands §§2–3 取链端点向量功 $T_{PQ}$ 和开带体力费用 $A_{PQ}$。有
$$
   \sum|T_{PQ}-G_1^V|\le C Y/m=o(P_*),\qquad
   \sum A_{PQ}\le C m^{\chi-1}M=o(P_*).
$$
于是 $\sum\min(G_{\chi_0}^V,T_{PQ}-2A_{PQ})\ge c'P_*$。保留每项至少 $c''P_*/m$ 者，$c''$ 足够小，再按起链序号奇偶取和较大的一半。保留和仍至少为 $P_*$ 的固定正倍。得到两两不共点的 $\mathcal A$，所需传功和障碍由 WorkRoutes 及 SeparatedBands 的证明给出。单项的 $C H_* Z_0$ 上界给 (3) 的个数。

对这批层用 [SignedPorts (1)](SignedPorts.md)。令 $b_{PQ}=\sqrt{\sigma h l(1+N)}$。若 $b_{PQ}>H_*$，直接用 $C H_* Z_0$。否则该式中 $b_{PQ} F_J$ 也仅按 $H_* F_J$ 求和。这就给出
$$
  cP_*\le C\left[\left(\sum b_{PQ}\right)(Z_0+H_*Y)
                      +Z_0/m+H_* M a_0^3\right].                  \tag{17}
$$
用了 ChainTransport (7) 的绝对误差和，且 $d$ 有界。由 (4)，$\sum b_{PQ}\le C\sqrt{L l/m}$，所以 $H_*Y$ 所给的项和最后两项都是 $o(P_*)$。于是 (17) 给 (2) 下界，再用 (2) 上界得 (3) 的余下结论。$\square$

**尚缺的估计。** (17) 的主要项仍可达 $m^{.008}$ 乘 $P_*$ 及对数。不能只用这两条上界排除 (1)。另有 $Y>m^{1-\beta}P_*$ 的大上墙力情形。两者都还可能给出完整的连续损失。

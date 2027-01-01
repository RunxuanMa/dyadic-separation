# 连续损失只需由正在张开的点对和墙隙支付

[WeightedKorn](WeightedKorn.md) 用局部长度的双向变化。[ProbeWork](ProbeWork.md) 用一侧开隙，但还要另计水平速度越界。这里得到一个只含**正向长度变化**的上界。它不含真实压力、接触图切换次数、连续下折次数或角速度。孔边保留任意非晶格构型。长度上界 $R_0$ 有限，可能很大，不等于接触距离。

## 1. 一侧不等式

取 [WallCalibration §1](WallCalibration.md) 的孔、势及网格条件。孔边再要求 [AnnularPairs 定理 3](AnnularPairs.md) 的法向和 $F_i$ 条件。对任意速度 $v$，沿用两文的记号。尤其 $D_{ij}$ 是物理距离的一阶变化，$r_i=1+\operatorname{dist}(X_i,K)$，$r_{ij}=r_i+r_j$。$B$ 只表示墙标记法向速度的绝对值和乘 $m$，不是反力。

**定理 1。** 有固定的 $R_0,C$。可任给充分小的固定 $\rho>0$，再取 $0<\epsilon\ll\rho$，在外部匹配至 $H\ge\epsilon/4$ 的假设下，所有充分大的 $m$ 适用下式。
$$
 \begin{gathered}
 W(v)=-\sum_i F_i\cdot v_i\ge0,\qquad
 P=P_{\rm out}+P_{\rm in},\\
 P_{\rm out}=\sum_{\mathcal E} r_{ij}(D_{ij})_+
                        +m\sum_w(-\nu_w\cdot v_i)_+,\qquad
 P_{\rm in}=\sum_{\substack{d_{ij}\le R_0\\
                  \min(r_i,r_j)\le\rho m}}r_{ij}(D_{ij})_+,\\
 \boxed{\quad W(v)\le C V,\qquad
   V+A+B\le C P,\qquad
   V=\sum_i|v_i|,\quad A=\sum_{d_{ij}\le100}r_{ij}|D_{ij}| .\quad}    \tag{1}
 \end{gathered}
$$
这里 $W\ge0$ 是前提，且假设 $|F_i|$ 一致有界。$\mathcal E$ 只含两端 $H_i,H_j\ge\epsilon/2$ 的参考格邻。$w$ 只用实际点所匹配的参考墙标记，含尚未贴墙的点。两类点对可有重叠。常数 $C,R_0$ **不随** $\rho$ **缩小而增加**。固定 $\rho$ 后的匹配常数和起用的 $m$ 下界可以依赖 $\rho$。

**证明。** 记 $N=V+A+B$，
$$
           M=A_{\rm out}+B+\sum_{H_i\le3\epsilon}|v_i| .
$$
先由 WallCalibration (1) 第二式有 $V\le C M$。由 AnnularPairs (2)，$A$ 的内层部分至多 $C(P+V)$。剩下每对的两端都离孔至少 $\rho m/2-1$，其附近的格邻都在 $A_{\rm out}$ 的范围内，只需 $\epsilon/\rho$ 充分小。用 WallCalibration (2) 及固定重数得
$$
                             N\le C_2(M+P).                         \tag{2}
$$
$C_2$ 对 $R_0\ge2000$ 一致。

按 $\chi(H_i)$ 与 $\beta_i=1-\chi(H_i)$ 分拆 $W$。前一部分用 WallCalibration (1) 第一式，后一部分用 AnnularPairs (4)。因为孔外的 $H$ 控制到孔距离，$\beta_i$ 支撑在 $r_i\le C_3\epsilon m$，在 $H_i\le3\epsilon$ 上不小于 $1/2$。故对任意充分大的固定 $L$，$R_0=200L$，
$$
 0\le W(v)\le C P-c M
     +\left(C/L+C\epsilon/\rho+C L/(\rho m)+o_\epsilon(1)\right)N .
                                                                    \tag{3}
$$
先选 $L$ 使 $C/L<c/(4C_2)$，然后选 $\epsilon/\rho$ 足够小，最后 $m$ 充分大，使总误差系数小于 $c/(2C_2)$。用 (2) 吸收即得 (1)。这没有借助孔内的格邻方向。$\square$

## 2. 真实点集满足的假设

只用 [AllClean 定理 1](AllClean.md) 的第一深窗，或 [SeventhForce §3](SeventhForce.md) 的第七宽度窗口，各按本身的参数及孔带。$0<c_0\le mg\le C_0<\infty$ 先固定。用真实物理点 $X_i$、$x_i=X_i/\ell$，$\ell=m-Eg^2/2$。记
$$
       a=\alpha n/\ell^2,\quad H=V_a-\tau_a,\quad
     F_i=\nabla_i S(X)/n
         =\frac1n\sum_{j\ne i}\frac{x_i-x_j}{|x_i-x_j|} ,
$$
$V_a$ 为连续极值概率测度 $\rho_a\,dx$ 的势，$K=\ell\{H\le0\}$。此处 $S$ 在物理箱中计。按第 1 节定 $\rho,\epsilon$。有固定 $0<z<1$，使开窗内相对起始损失不超过 $z$ 的所有闭值全局最优者，在充分大网格上都能用 (1)。逐项说明如下。

1. 有界亏损以及固定正孔给 [WeightedKorn §2 (5)](WeightedKorn.md) 的覆盖及孔深界。那里使用的是经验孔，距此处连续孔的物理 Hausdorff 距离为 $O(1)$。经验孔内无站点，两凸体支撑函数相差 $O(1)$，故站点也不深入当前孔超过常数。在距此孔充分远处的半径二覆盖不变。所需的负能量、负势及表面输入在第七宽度由 [SeventhForce §3 第 1–4 项](SeventhForce.md) 及 [SeventhRadius §4](SeventhRadius.md) 核对，使用固定正孔带的正法向导数。两种孔带均可使孔及充分小的次水平集在中心半径 $.05$ 内。势为欧氏距离的平均，严格凸，梯度等度连续。具体可在任意基点附近先去半径 $r$ 的小盘，误差 $O(r^2)$，其余核梯度在基点移动时有一致模。边界法向导数的正下界和紧性给所需外侧距离比较。
2. $F_i-\nabla V_a(x_i)=o(1)$ 一致。确实沿参数收敛的子列，经验概率及其连续目标有同一弱极限，由负型能量趋零和零质量测度的严格负型，见 WeightedKorn §2。也可先在子列取两种概率各自的极限，再由能量判等。在半径 $r$ 盘内，经验质量至多 $C(r+1/m)^2$，连续质量至多 $Cr^2$。截掉核的奇点用弱收敛，再令 $r$ 趋零。故 $F_i$ 在充分薄的孔边带中模有正下界且与最近外法向夹角小于 $.1$。最近点在内侧时相距 $O(1)$，切线条件仍给有符号法向表示。
3. AllClean (1) 直接给每个固定孔外余量的完整匹配。第七宽度用 SeventhForce §3 第 4 项。在相对损失为 $o(1)$ 的任意序列上，固定外部都有完整匹配及 $O_\epsilon(1/m)$ 的误差。若没有统一 $z$ 和匹配常数，则可让 $z\downarrow0$，常数和网格下界同时趋于无穷而取违例，矛盾。轴序只按合格标号选，允许不同最优者取不同轴序。
4. 以上取 $z$ 在 $\rho,\epsilon$ 之后。没有要求在一个固定的非零损失段上可以把 $\rho$ 任意缩小。

## 3. 开窗上的直接结论

沿任意正则最优支，以 $E$ 求导，$v_i=X'_i$。每个墙标记用**实际**内侧墙隙 $b_w$，如右墙为 $\ell-X_{i,x}$，下墙为 $X_{i,y}$。令
$$
 \begin{split}
 {\cal P}(E)={}&\frac1m\sum_{\mathcal E}r_{ij}(d'_{ij})_+
         +\sum_w(b'_w)_+
       +\frac1m\sum_{\substack{d_{ij}\le R_0\\
                      \min(r_i,r_j)\le\rho m}}r_{ij}(d'_{ij})_+ .
 \end{split}                                                       \tag{4}
$$
所有权及点对的选择只在当前构型读取，不对它们求导。活跃接触及贴墙的导数均为零。对开窗左端 $s_0$ 用
$D(E)=[F_n(1/\ell(s_0)+)-F_n(1/\ell(E))]/n$，$Z=D'$。则
$$
 \boxed{\quad
 Z+\frac{1}{m}\left(\sum_i|X'_i|+
             \sum_{d_{ij}\le100}r_{ij}|d'_{ij}|+
                         m\sum_w|\nu_w\cdot X'_i|\right)
          \le C\big(m^{-1}+{\cal P}(E)\big).
        \quad}                                                     \tag{5}
$$
事实上 $W(v)/m=(\ell/m)Z+\lambda F_n(1/\ell)/n^2>0$，$\lambda=ng^2/(2m)$，由物理得分 $S=\ell F_n(1/\ell)$ 直接求导。右墙和上墙有 $-\nu_w\cdot v_i=b'_w+g^2/2$，另两墙无加项，标记数 $O(m)$。代入 (1) 即得。

记 $\mathcal G_j$ 为每窗 $0<D<z$ 的正则集，$H_{j,z}$ 为只用开窗内部跳过层与 $(0,z)$ 交长的合计。给任意固定一组九窗，每窗宽 $h_j$，有
$$
        9z-\sum_j H_{j,z}
              \le C\sum_j\left(h_j/m_j+
                              \int_{\mathcal G_j}{\cal P}_*(E)\,dE\right).
                                                                    \tag{6}
$$
$\mathcal P_*$ 可取每点所有最优支及合格标号的下确界，有限解析分割及固定网格的有限标号保证可测，连续孔参数也可直接用其连续依赖。用 [ProbeWork §2](ProbeWork.md) 的严格左右端约定逐窗积分即证。可以在每窗任一正则可测子集单独使用 (5)。

**反向检验。** 若九窗全连续，固定 $z$ 后令 $n$ 充分大，(4) 的正向变化积分和至少为 $9z/C-o(1)$。无论真实压力多大，只让已接触的完整排转动而不使其他上述长度或墙隙打开，能承担的损失至多 $O(\sum h_j/m_j)$。孔外只计 $d_{ij}=1+O_\epsilon(1/m)$ 的邻边，墙隙也是 $O_\epsilon(1/m)$。孔边仍计长度可至 $R_0$ 的短弦，内含任意缺陷。没有沿多次换支把单个间隙的振幅误作累计正变化上界。尚未得到 (6) 右端严格小于 $9z$ 的独立估计。

# 选一个孔边薄层，并控制跨越孔尖的整条水平带

这里的点数始终为 $n$。在源端比较势时会借用稍大孔的连续势，**不**需知道那个点数的离散最优值。将 [MovingTest](MovingTest.md)、[SmoothStrip](SmoothStrip.md) 和 [CapTrace](CapTrace.md) 接合起来，要解决两个积分问题。

* 位移的总质量有界，但它可以靠近孔边。只要求一层中质量趋零。
* 在孔顶高度换取样方式时，留下横跨方形的空档。该处不能仅靠所选薄层。离孔较远的部分用逐列估计。

## 1. 设置与结论

用 MovingTest 的 $n,m,k,g,\ell,\sigma,X,d\le D_0,K,L,W_0$ 和固定正孔小紧带。假定 $0<c_0\le mg\le C_0$，$1.28\le E\le1.31$，不要求 $X$ 最优。取
$$
 \begin{gathered}
 0<\theta<1/9,\qquad
 2\theta<\gamma_0<\gamma_1<2/9,\qquad
 0<\eta<\min(.0001,1-4\gamma_1-\theta),\\
      m^{-\gamma_1}\le\delta\le m^{-\gamma_0},\qquad
              \rho=\delta,\qquad
              K_\circ=K_{\alpha n/m^2},\quad L_\circ=L_{\alpha n/m^2}.
 \end{gathered}
$$
后两符号用面积参数作下标，$L_a=V_a-\tau_a$。$K_\circ$ 和 $K$ 的 Hausdorff 距离为 $O(m^{-3})$。距离和水平带用 $(x,w)$ 计，$w=(y-1/2)/s,\ s=\sqrt3$，积分仍按 $dx\,dy$，梯度也是单位方形 $(x,y)$ 中的梯度。

取 [CapTrace](CapTrace.md) 的常数 $A,B$ 和 $a_*=D+\omega<.03$，$\omega>0$ 充分小，先固定。$T$ 在下文只用作带域的记号。定义
$$
      T=\{|w|<a_*\}\cap Q,\qquad \Phi=\phi_\delta*W ,
$$
$W$ 用 MovingTest (4) 的实际位移零延拓，盘的约定见下。核在 $(x,y)$ 的单位圆盘支撑。两侧固定余量网允许加增厚盘，有界位移处的局部卷积使用反射插值，详见第 3 节。

**定理 1**　沿取出极限及固定外部缺数组的子列，可取上述尺度 $\delta$ 及一个辅助连续孔 $K'$，有 $K+B(0,1000\delta)\subset K'\subset K+B(0,C\delta)$，相应势差 $L'$。有
$$
 \frac{F_n(1/m)-S_\ell(X)}n\ge
  \frac{mg}{\alpha}\int_{Q\setminus K'}\nabla L'\cdot(W_0-\Phi)
             +\sum_D q_D L_*(z_D)-o(1).                           \tag{1}
$$
同一尺度有满足 CapTrace 假设的 $(u,v)$。其中 $v$ 是 [SmoothStrip §2](SmoothStrip.md) 的镜像子网卷积 $V_0$ 加一个介于 $0$ 和 $o(m^{-\theta})$ 之间的函数。在 $T$ 中取 CapTrace (3) 的格场 $W^c=(s\tilde u,\tilde v)$，任一格奇偶类均可。延拓到基本胞，缺标号处填零。则
$$
 \begin{gathered}
        m^{-2}\sum|W_P^c|\le C,\qquad
        \sup|g W_P^c|=o(1),\\
 \int_{T\setminus K_\circ}\nabla L_\circ\cdot W^c
       =\int_{T\setminus K'}\nabla L'\cdot\Phi+o(1).               \tag{2}
 \end{gathered}
$$
允许末端边界挪动固定个格步。等式对把两个梯度同时换为同一个一致有界、等度连续的向量场也成立。不声称两张场在移动孔边上强收敛。

## 2. 一次选层，两种估计

固定格轴序和奇偶性，按 [MovingDisks §2](MovingDisks.md) 取同一个外框。令 $\Pi$ 为到该无限参考格的一种最近点选择。用原构型的每一点 $X_i$，在相应的单位坐标加质量
$$
        \frac{|X_i-\Pi X_i|}{g m^2},
$$
只计距孔至少 $m^{-\gamma_1}/1000$ 的外点，得测度 $\mu$。由 [ReverseHeights §1](ReverseHeights.md) 的 (2) 及其后带权方块链，$\mu(Q)\le C$。这里仅对外部求和，那一节末尾在孔内用到最优性的部分完全不需要。也可按 [MovingSquares §1](MovingSquares.md) 证明 (2) 的交换求和直接对最近格误差做，单位尺度例外按格子覆盖半径计。格轴序在所有尺度均相同，盘外小位移自动是最近格误差。

写 $L_m=\log^3(2m)$。从允许区间中取二进的 $\delta$，使
$$
     \mu\{\,2\delta\le\operatorname{dist}(z,K)\le L_m\delta\,\}
                          =O(\log\log(3m)/\log(2m))=o(1).         \tag{3}
$$
每个点至多在 $O(\log L_m)$ 个这样的层，选择数 $\gtrsim\log m$。该选择可供全部固定的薄层常数使用。

对选定的 $\delta$，在离源孔至少 $c\delta$ 处用 MovingDisks，$c$ 取充分小的固定常数。取 MovingTest (4) 的 $W$，未用标号为零。固定正余量处也可再对相应的固定余量盘填零。对每个固定 $C_1$，有
$$
  \int_{\{\ ||w|-D|\le C_1\delta,\ \operatorname{dist}(z,K)\ge 10\delta\}}
                         |W|=o(1).                                \tag{4}
$$
到孔距离至多 $L_m\delta/2$ 的部分已由 (3) 控制，基本胞和 $W$ 的坐标变更都只需 $O(1/m)$ 缓冲。其余部分用 [ChainBlocks (3)](ChainBlocks.md)，取物理余量 $r=c' m L_m\delta$。每个物理单位列箱在该带只有 $O(m\delta)$ 个点，故该部分积分至多
$$
        \frac{C m\delta}{g m^2}\ \frac{m\log(2m)}{r}
              \le C'\frac{\log(2m)}{L_m}=o(1).
$$
逐列估计只用该文第 2 节的外部方块链，不涉及孔内排除。若直接在 $r\asymp m\delta$ 处用它，就只得到对数上界。对 $\Phi$ 在 (4) 中将下限换成 $20\delta$ 后同样成立。离孔在 $20\delta$ 至 $C'\delta$ 间的任意区域上，$\int|\Phi|=o(1)$ 也由 (3) 得到。

## 3. 检查改变核尺度的两项输入

取 $K'=K_{a-C_2\delta}$，$a=\alpha n/\ell^2$，$C_2$ 固定充分大。由 MovingTest (3)，可使 $K'$ 在 $(x,w)$ 坐标中有上述余量，且在源孔边有 $L-L'\ge c C_2\delta$，$c>0$ 与 $C_2$ 无关。检验 MovingTest 定理 1 的源端证明，取 $\rho=\delta$。其 §3 的 $H_0$ 中系数另取充分大的常数。固定管内保留至少一半的势差余量，卷积增加至多 $C\delta$，先令 $c C_2/2>C$。$K'$ 边距 $O(\rho)$ 的二阶计算层及其固定厚度缓冲离源孔至少 $100\delta$，在该计算中所需的核半径倍数可取十。故原 (5) 与非负性仍成立。移动盘及边界各项使用
$$
 \begin{split}
  B_d=O(m^\eta/\delta),\quad A_d=O(1/(m\delta^2)),\qquad
  &A_d B_d+B_d^3/m+B_d^2/(m^2\delta^2)=o(1),\\
  &A_d^2/\rho+B_d^2/(m^2\rho)+1/(m\rho^2)=o(1).
 \end{split}
$$
负投影和基本胞变差继续由 MovingDisks、[RowIslands (5)](RowIslands.md) 给出。固定紧集的额外盘满足同样的界。MovingTest §§3.1–3.3 的余项因此全为 $o(1)$，其中拼接容差仍在极限之后趋零。证明只用 $K'$ 的连续势、孔的嵌套和相应 $C^1$ 界，不要求 $a-C_2\delta$ 是某个整数点数的面积参数。这给 (1)。

再用 [SmoothStrip](SmoothStrip.md) 的长排反射、二倍网、插值卷积及导数修正，取
$$
                P_0=m^\eta\delta^{-3},\qquad \rho=\delta .
$$
在离孔 $60\delta$ 以上使用。其 (4) 右边 $C P_0/m$ 不变。在 (5)–(6) 中，卷积在离孔 $60\delta$ 上有充分余量，$|w|\ge D+10\delta$ 时各核截面完整，截断导数乘 $\rho= \delta$ 仍有界。修正幅度为
$$
        O(P_0/(m\delta))=O(m^{\eta-1}\delta^{-4})
                                  =o(m^{-\theta}),                \tag{5}
$$
导数为 $O(P_0/(m\delta^2))=O(\delta^{-3})$。于是 $(u,v)=(U_c/s,V_c)$ 满足 CapTrace (1) 及一致上界、导数界。此处无须 (5) 为 $o(\delta)$。镜像长排插值与普通延拓之差按 SmoothStrip §1 仍为 $o(1)$ 于 $L^1$。因此在可用域
$$
        \|(s u,v)-\Phi\|_1=o(1).
$$
在距孔为固定倍 $\delta$ 的可用处，卷积仅使用 $3\delta$ 邻域中的实际源点，基本胞、插值和格位偏差在此已包含。每一顶点至多按 $C/(m^2\delta^2)$ 的权重进入卷积，且远离竖镜，故 (5) 及 (3) 给 CapTrace (2)。在两竖墙或 $|w|\ge D+\omega/2$ 的固定小邻域，另用固定余量盘，实际保留位移除以 $g$ 有界，该场也有界。

## 4. 换取样位置

按 CapTrace 在中带构造。改值集合的归一化绝对和为 $o(1)$。直接读数的部分分成四个区域，两侧用向近墙的相似变换，上下两条全宽带用竖向平移。每张图一一，行列式为 $1+O(\delta)$，位置改动 $O(\delta)$。用相应基本胞的并来积分。读数点有至少 $100\delta$ 的余量，可在整胞上直接计算，按格点采样与积分之差为 $O(m^{-1}\delta^{-3})=o(1)$。靠墙基本胞可截断，或向外延拓一个格步，有界位移足以支付。由第 3 节和 $\|\Phi\|_1\le C$ 即得 (2) 的总量界。最大位移用 $g\delta^{-2}=o(1)$。

将 $K_\circ$ 的截断换成按格标号取舍，只需边界带 $O(1/m)$，费用 $O(1/(m\delta^2))$。在上述各图换元，并用 (5) 后的 $L^1$ 比较换成 $\Phi$。梯度与雅可比的误差是 $o(1)$，因 $\|L_\circ-L'\|_{C^1}=O(\delta)$、一致连续模及总量界。与 $T\setminus K'$ 比较，图像计数只可能在以下位置不同。

* 墙边或 $|w|=a_*$ 的 $O(\delta)$ 带，由固定余量界处理。
* 距孔 $O(\delta)$ 的区域。其中图像和 $T\setminus K'$ 都离孔至少 $20\delta$，由 (3) 处理。
* $||w|-D|=O(\delta)$ 的整条带，由 (4) 处理。

确实，离开这些位置时可用所在块的逆映射，原像必在同一块，且没有改值。中间两半的分界线在 $|w|<D-10\delta$ 内位于孔中，不另带来缺口。图像重数至多四。这给 (2) 和等度连续权重的版本。$\square$

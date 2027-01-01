# 第七宽度在几乎全部起始得分层也有大的上墙反力

[SeventhForce (1)](SeventhForce.md) 给上墙力上界。为排除大水平压力只靠水平孔尖附近的异常放大，下面单独把 [AllTips (1)](AllTips.md) 所需的局部估计放到这个孔带。只用同一点数开窗。不把原 $1.29$ 窗的临界值、容量或选网数值搬过来。

## 1. 结论

固定 [SeventhForce §1](SeventhForce.md) 的闭孔带及 $0<c_0\le mg\le C_0$。固定
$$
                .111<\nu<\xi<\kappa<1/9,\qquad \eta=10^{-4}.
$$
取该文的开窗 $(s,t)$，相对起始归一化损失 $y=\mathfrak l(E)-a$。$B_x,B_y$ 取右墙、上墙反力，密墙水平，$f_i=c_f\nabla_i S/n^2$，$c_f\ge0$。写
$$
     F=\sum_i|f_i|,\quad M=m^2\max_i |f_i|,\quad
     X=B_x+F,\quad Y=B_y+F,\qquad
     P=\max(X/m^2,M/m^{.889},Y/m).
$$
$\mathcal C$ 是全部水平最短贯穿链上的边，含零荷载边。$D$ 是当前孔在 $w=(y_{\rm pos}-1/2)/\sqrt3$ 方向的半高，$\xi_e$ 表示接触边在单位方形中的中点横坐标减 $1/2$，与指数 $\xi$ 分开。

**定理 1。** 对充分小的固定 $a_*>0$ 有固定 $\delta,z>0$，使每个充分大的合格网格在 $s<E<t,\ 0\le y\le z$ 的每个闭值全局最优者、每一份上述非负平衡都有
$$
 \begin{split}
     \sum_{\substack{e\in\mathcal C,\ |\xi_e|\le a_*\\
                       ||w_e|-D|\le\delta}} l_e d_{e,y}^2
          &\le C m^{-\eta}P,\\
          X&\le C(mY+m^{1.1109}M).                              \tag{1}
 \end{split}
$$
$d_e$ 为实际单位接触方向。$a_*$ 可按孔带几何取得任意小。若 $M\le C_*m^{-.111}Y$，则 $X=O(mY)$，首行右端可取 $C m^{-1-\eta}Y$。这里和下文常数可依赖所有先固定的参数，不要求对 $C_0$ 一致。

在正则点使用 $c_f=1$。对任意固定数目的同点数网格，记 $Z=\mathfrak l'(E)$，只在 $0<y<z$ 的开窗正则点上计。除总量 $O(n^{-(\xi-\nu)/2})$ 的连续损失外，所有这些点的每个最优者、每一份真实得分平衡都有
$$
 \boxed{\quad p>m^{1+\nu},\qquad
     B_y\asymp p/m\asymp Z,\qquad B_x/p=1+O(1/m),\qquad
       \sum_{\text{(1) 首行}} l_e d_{e,y}^2/g
                                \le C m^{-\eta}B_y .\quad}        \tag{2}
$$
其中 $p=-t_{\rm phys}F'_n(t_{\rm phys})/n^2$。对非零非负自应力则不需删层，$B_y>0,\ B_x\asymp m B_y$，且有同样的末式。支撑点若满足 [AllClean §2](AllClean.md) 的斜率条件且 $m^\nu\le q$，在该文的严格正平衡上也有 $B_y\asymp q$ 及同样的末式。

## 2. 核对 (1) 所需的输入

沿用 SeventhForce §3 的稍大固定带。$1.30\le E\le1.34$，$\ell=m-\sigma,\ \sigma=Eg^2/2\asymp m^{-2}$，$d_{\rm score}=O(1)$。分清下列输入的范围。

1. [SeventhRadius §§2–4](SeventhRadius.md) 保证带权表面估计保留正缺陷系数、负距离能量和点的负势差费用。连续孔在半径 $.00327$ 的圆盘内，固定紧带上有一致正的内半径、边界法向导数和曲率下界，曲率有上界。两尖外部二次分离、内切圆、墙带权下界均有统一常数。[ChainBlocks §2](ChainBlocks.md) 末段的换点排孔只用上述能量和势差、有界亏损、全局最优性，给孔内 $O(1)$ 物理厚度。共同格在固定外框由 SeventhForce §3 第 3–4 项取得，存在所需固定 $h_*$ 和再缩小的 $z>0$，使其距孔 $h_*$ 以外完整，位移 $O_{h_*}(1/m)$。这是固定外框的结论。若任意小 $z$ 均失败，取 $z\downarrow0$ 与 $m\to\infty$ 的违例，用该处的同点数退让比较即矛盾。支撑点同理。

2. 向内缩小外部余量时，[ChainBlocks (3)–(6)](ChainBlocks.md)、[ChainTransport §§1–3](ChainTransport.md) 以及 [ReverseHeights (1)](ReverseHeights.md) 的几何输入为距孔 $r$ 以上误差质量 $O(m/r)$、距离加权质量 $O(m)$、共同外框与孔内排除。前二者由第 1 项的正权费用以及 $f_a\ge c\,\operatorname{dist}(\cdot,K_a)$ 给出，墙、角处只需原来的常数界。四十倍扩大仅在距孔余量内进行，在任一固定的外框接到同一格，近孔沿外法线起走。最短链用 $\sum(1-d_{e,x})=\sigma$ 和孔尖二次分离，得振幅 $O(m^{-4/7}\log^{1/7}(2m))$。不调用 ReverseHeights §2 的图比较或其数值上界。[MovingDisks](MovingDisks.md)、[AnchoredDisks](AnchoredDisks.md) 与 [AnchoredGaps](AnchoredGaps.md) 用上述质量和振幅，格标号的覆盖、删盘及邻块重叠只涉及尺度比。对 [TipRefill](TipRefill.md) 和 [TieredRefill](TieredRefill.md) 的局部换点，所有尖端图块的物理长宽均为 $o(m)$，在任一预取足够小的固定图块内有 $|b'(x)|=o(1)$（这里在实际使用的缩小区域上），高度下降与横距平方除以 $m$ 可比。其权的两阶界 $C/m,C/m^2$、正部下界 $c z_{\rm dist}/m$ 及实际站点的常数厚度仍由第 1 项给出。链横移用 $O(m^{-2})$。故重铺、权误差及幂次均保持，不要求孔半径趋零。

3. [CollarStress](CollarStress.md) 用六个法向小弧上的局部重新归一化。该文角宽 $.003$ 是法向角，和孔半径无关。固定小弧及稍大缓冲有一致正长度，局部极限排除非晶向切线的正应力只用共同晶向、正权余量、局部截力界和原全局换点，参见 SeventhForce §3 第 5 项对 GrowingStress 及边界极限的核对。这里可用 $m^2\max|f_i|=M$，不要求已知 $M/Y$ 小。[StartingCuts (1)](StartingCuts.md) 使用水平孔尖到法向角 $\pi/3$ 附近的弧，$-b'(\xi)\asymp \xi$，斜率模小于 $.7$，可先在法向角上留固定余量。两个投影、例外圆盘与 [GrowingFace (1)](GrowingFace.md) 所需 $c_*a^2$ 高度缓冲照取，所有上限半径可依赖孔带再减小。这里使用带 $M$ 项的截力界，没有将非零体力当成零体力。

4. [SinglePort (3)](SinglePort.md)、[InnerGate §§2–4](InnerGate.md) 虽写了 $E\le1.31$，所需部分只使用前述匹配、振幅、截力、$g\asymp m^{-1}$ 和 $\sigma\asymp m^{-2}$。具体为 $|x_i-i|\le\sigma$、相距 $j$ 步的链高差 $\le\sqrt{2j\sigma}$、两相邻链段的端口横向费用 $O(m\sigma)$ 乘局部截力，以及 [MarkedWork (1)–(2)](MarkedWork.md) 的平方功和交叉项。小矩形及环的余量均由第 2–3 项支付；实际用的是 [AllPressure (2)](AllPressure.md) 的 $P$ 版本，$X\le m^2P,\ Y\le mP,\ M\le m^{.889}P$，不用 InnerGate 的小上墙假设。该文末段延至固定半径，$\zeta=10^{-5}$，新增环的非根号项指数 $-1+8\zeta+.889$、根号平方指数 $-1+12\zeta+.889,-1+9\zeta$ 均有严格余量。没有用 [EighthCut (2)](EighthCut.md) 中的正则换算、[FirstUnit 定理 2](FirstUnit.md) 的点数平均或 $mg\le .51$。

据此用 AllTips §1 的固定半径证明。取其截断半径为这里 $a_*$ 的四倍，在两翼到实墙的区间保留所需固定余量，最后才定 $h_*,z$。坏带和单口费用 $O(m^{-\eta}P)$，最近格体力费 $O(M/m)$。好带减逐排横移均值，翼段竖力加体力 $Z_J=O(M+X/m^2+m^{-4}Y)=O(m^{.889}P)$，水平平方功 $O(Z_J/m+X/m^3)$，交叉项 $O(m^{-.555}P)$，均为 $O(m^{-\eta}P)$。这给首行。截断外全部链段有固定孔外余量，[LocalEnvelope (1)](LocalEnvelope.md) 费用为 $O(Y/m+(X+Y)/m^3)$。故用 [IntegerPaths (1)](IntegerPaths.md) 有
$$
      X/m^2\le C\big(Y/m+m^{-\eta}P\big).
$$
吸收 $m^{-\eta}X/m^2$，$2-.889-\eta=1.1109$，即得 (1)。若 $M\le C_*m^{-.111}Y$，则 $1.1109-.111<1$，故 $P=O(Y/m)$。

## 3. 真实得分层及两次选窗

正则点 $p=B_x+B_y-F_n/n^2$ 且 $M+F\le C$，于是 $p\le C(m^{1.1109}+mB_y)$。由于
$$
                     Z=\frac{ng^2}{2\ell}p\asymp p/m ,
$$
$p\le m^{1+\nu}$ 上积分至多 $C m^{\nu-\xi}$。在其余点 $p/m\le C B_y$，另一方向用 SeventhForce (1) 给 $B_y\le C(1+B_x/m)$，于是 $B_x=p+O(1+p/m)$，$M/Y\le C m^{-\nu}$。这证明 (2)。自应力直接用两式，此时 $Y=0$ 迫使 $X=0$，再用坐标测试即为零。支撑点把 $p$ 的位置换为总反力 $2m q/(ng^2)$。

每窗首段的连续损失总量仍等于 $z-H_{m,z}$，$H_{m,z}$ 是开窗内被跳过的得分层与 $(0,z)$ 的交长之和。左端闭值等于右迹，右端闭值超过 $a+1$。所以同点数任意固定多组 [NineGrids](NineGrids.md) 在这个孔带中，若有无跳组，除去长 $O(n^{-(\xi-\nu)/2})$ 的共同相对得分层外，可同时用 (2)。对 [NormWork (6)](NormWork.md) 这只补出有固定参数依赖的反向常数，并没有抵消其 (7) 的 $N$ 因子。

**密度一推论。** [PhaseTargets §4](PhaseTargets.md) 的选取可加强为，每个所选窗除去合计 $o(z_n)$ 的正则得分层外，余下全部正则层上的每个全局最优者和每一份真实平衡，两半至 $d=.002$ 附近长排口的斜增高绝对值和（按连续斜段及流量积分）为 $o(1)$，用 $B_y=1$ 归一。给定阶数先选该文的有限相位，再固定个别孔带、$mg$ 紧带，在该阶将 $z$ 取各要求的最小值。用 (2) 的反力下界，指数取 $\nu$ 以下任一固定正数。最后把该阶起始整数再加大，使低压例外在各窗的总量小于 $z$ 除以阶数。按原来的例外密度几何级数取对角即得。被跳过层在其起点另用自应力时也成立，见 [LayerStress](LayerStress.md)，但该层本身未必被取得。这里仍未得到 $\nu>1/2$，所以不能对所有这些正则层调用 HalfRays 的切点结论。

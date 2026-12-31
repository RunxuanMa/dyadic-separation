# 只压缩高度后，功和截力仍落在同一薄层

从 [InsideCuts](InsideCuts.md) 的内矩形继续向孔尖靠拢。保留其横向截断的物理宽度 $U\asymp m^{.864}$，独立把传功层的最大物理高度压到 $O(m^{.700})$。在这个高度上若按沿用的抛物尺度同时缩窄横向，$H_*^2=O(U\sigma)$ 会失效。

## 1. 固定点数的适用条件

沿用 InsideCuts §1，取
$$
   M\le C m^{.889}P_*,\qquad Y\le C m^{.890}P_*,\qquad P_*=X/m^2>0 .
                                                               \tag{1}
$$
$Y=B_y+F$，$M=m^2\max |f_i|$，$L=\log(2m)$，$l=\log(2L)$，$T_*=\sqrt{m/(Ll)}P_*$。记
$$
    b\asymp m^{-.136},\quad \rho_b=c_*b^2/4,\qquad
    \rho_c=c_*m^{-.300}/4,\qquad
    Z_c=\sup_{\big||w|-D\big|\le4\rho_c}
                             \lambda_m(w)\{|\xi|\le4b\}.
$$
横向的 $b,\chi_b$ 取 InsideCuts 所用的确切值。高度按共同通道的 $w$ 计算。

**定理 1**　对两尖各保留 $\big||w|-D\big|\le\rho_c$ 高度内的链，带的两条端链必须都在同一侧的所留组内。[OrderedPower (1)](OrderedPower.md) 仍成立，$c_i$ 用上述带和 $G_{\chi_b}^V$，其余全置零。两个组以外的 $r_i$ 之和至多 $O(m^{-1/10000}X)$。有
$$
       c T_*\le Z_c\le C L m^{.508}P_*,
       \qquad M b\rho_c=O(m^{.453}P_*)=o(T_*) .                  \tag{2}
$$
实际截线上可用 [SideSag (4)、(7)](SideSag.md) 的有符号比较，(1) 中的链集合可改小到本篇的 $5\rho_c$。在 [NineGrids §3](NineGrids.md) 取 $.111<\nu<1/9,\ 0<\omega\le\nu-.110$ 时，任一红色层的见证平衡满足 (1)，不需删去点数。$\omega$ 的范围比 InsideCuts 小。

## 2. 按高度单独分组

在 InsideCuts 保留的同一侧 $\rho_b$ 内，把距尖高度在 $(\rho_c,\rho_b]$ 的链按二进高度分组，最后小段可以并到邻段。分界上所跨的 $O(L)$ 对至多付 $O(L H_* Z(b))=O(m^{-.06}P_*)$ 截断单口费，$H_*=m^{-4/7}L^{1/7}$。通道高度比尖还向孔内的偏差至多 $O(1/m)$，不需额外分组。以下对每组中原先保留的坏层的**任意子族**估计 $\sum G_{\chi_b}^V$。

记组的单位高度尺度为 $m^{-v}$，$.272\le v\le.300$，固定倍数容差并入常数。用 [InnerGate §3](InnerGate.md) 的分割法，工作横宽取 $8U$，$U=c_1mb$，只需常数个块。上下排带覆盖本组且有定宽外缓冲，排数上界 $R=C m^{1-v}\le U/10$。此处每一块都靠**高度**保持离孔至少 $c m^{-v}$ 的余量，包括扩大工作区和缓冲，不需从轴线旁移开。按 InsideCuts (2) 大尺度上界，取实际截力加体力
$$
           Z'\le C L m^k P_*,\qquad k=.508 .
$$
确实支撑及缓冲仍在原上界适用处，体力费用 $O(M b m^{-v})$。下尖按反射选格。

令 $\kappa=10^{-6}$。以 [MovingDisks (1)、(3)](MovingDisks.md) 和 [MovingSquares (1)](MovingSquares.md) 在余量 $cm^{-v}$ 给出的数据记
$$
 \begin{split}
 A&=C m^{-1+2v},\quad B\le C m^{v+\kappa},\quad
 S\le C L m^v,\quad Q\le C m^{-1+3v},\\
 T&=BA+Q\le C m^{-1+3v+\kappa},\qquad D_1=S+B^2 A\le C L m^v .
 \end{split}                                                      \tag{3}
$$
这里 $A$ 是盘外位移界，$D_1$ 与孔半高 $D$ 无关。用定宽盘缓冲时先在较大工作区取盘，两种估计可用盘的并。$m^{-v}\gg m^{-1/3}$，$\sqrt m\,m^{-3v/2}\to\infty$，$d$ 有界。$B^2=o(R)$ 由 $3v+2\kappa<1$，$UA\gg1$，$\sigma B=O(A^2)$，$Q=o(1)$，$(m Q)^{2/3}=O(m^{2v})=o(U)$。并且 $H_*^2=o(U\sigma)$ 来自 $.136<1/7$。

## 3. 只用高组的计数

所留坏层数 $N\le C L m^v$，由 InnerGate (5) 的证明，分组处已切断，扩大后的测度在高度方向不靠近尖。各层排高差为 $h$，有 $\sum h\le R$ 及 $\sum\sqrt h=O(\sqrt{mL})$。对 [SparseGaps (1)](SparseGaps.md) 可用
$$
         A_0\le H_*+O(Lm^{v-.864}) .
$$
将该式、(3) 代入 [ColumnCollapse (1)](ColumnCollapse.md)。除去 $P_*$、固定次对数和至多 $m^{3\kappa}$，非根号项的指数依次不超过
$$
 \begin{gathered}
   -4/7+k,\quad -1+3v/2+k,\quad -8/9+v+k,\quad v-.864+k,\\
       -4/3+8v/3+k,\quad \max(-4/7,v-.864)+k,\quad -1-v+k .
 \end{gathered}
$$
此处最小值取含 $N^{5/9}$ 项，$B^{3/2}/m$ 的两次费用同阶。根号项除以 $P_*$ **再平方**的两项指数是
$$
 \begin{split}
  -2+(1-v)+.890+(-1+3v)+k&=-.602+2v,\\
  -2+(1-v)+.890+2(-1+2v)+2-.864&=-.974+3v.
 \end{split}
$$
前者至多 $-.002$，后者至多 $-.074$。无一项需要 $A^2=O(U\sigma)$。故即使选取所有 $G_{\chi_b}^V>0$ 的对，全部新增组之和也为 $O(m^{-.0005}P_*)$。见[有理检验](../certificates/shallow_power.py)。

## 4. 回到截力

对任意连续一段链套用 InsideCuts 版的 OrderedPower (3)。去掉两组以外容量至多付上节费用及分界单口费除以 $2\sigma$，即 $O(m^{-.0005}X)$。原 $m^{-1/10000}$ 前缀误差不受影响，再做原贪心即可。两组外链的最小流量总和由至多三段应用同式。两组内有 $\sum (G_{\chi_b}^V)_+\gtrsim P_*$，只计有容量的带即可。按 [SignedPorts (1)](SignedPorts.md) 用独立参数 $(a,\rho)=(b,\rho_c)$，这里 $mH_*^2=o(b),\ 10/m\le\rho_c\ll b^2$。和 InnerGate (17) 一样，若单层根号系数超过 $H_*$ 则直接用两个口的 $O(H_* Z_c)$。故
$$
      cP_*\le C\left[\sqrt{Ll/m}\,(Z_c+H_*Y)+Z_c/m+H_* M b\rho_c\right].
$$
最后两种带 $H_*$ 的误差均为 $o(P_*)$，得 (2)。

在 SideSag 中选本篇的横截线，涉及链在尖下至多 $O(1/m)$，上界至多 $4\rho_c+O(1/m)<5\rho_c$，其余各项只有相同或更小的费用。最后红色见证有 $p>m^{1+\nu}$ 及 $Y=O(m^\omega)$，$X=p+O(Y)$，故 $Y/P_*=O(m^{1+\omega-\nu})$，$M/P_*=O(m^{1-\nu})$，给出 (1)。$\square$

此处只限制实际供功的高度。落在此区的接触障碍仍可能伸出所测横段，$Z_c/T_*$ 的现有上界仍有 $m^{.008}$ 乘对数的余量。

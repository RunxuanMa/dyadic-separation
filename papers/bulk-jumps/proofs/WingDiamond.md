# 用原点数的得分比较，把外翼横移归到一条近墙斜路

[WingBudget](WingBudget.md) 给出按孔半径三次方计的积分上界。在承受中央横功的较小区域，这里得到一个零值判据。只改一翼的外部，孔边、另一翼及两头完整排的能量都不用重做。代价是比较仍有 [SameTransfer](SameTransfer.md) 的能量退让。路上读数取自该文目标格场，未断言原始有限构型上有一条完全接触的斜路。

## 1. 输入和结论

取 [AllWings (1)](AllWings.md) 的第一深窗序列，固定 $0<\kappa<1/9$，
$$
  g=m-\alpha k,\quad mg\to G\in(0,\infty),\quad
  \mathfrak l(E;Y)=O(1),\qquad
  \mathfrak l(E;Y)-\mathfrak l^+(E-m^{-\kappa})=o(1) .             \tag{1}
$$
用 $Y$ 指实际可行构型。也可在 [SeventhForce §3](SeventhForce.md) 明确核对过的第七宽度附近，仍要求 (1)。两种情形分别使用其几何输入，不互相代入表高或反力比。固定格向及孔外强极限 $(s u,v)$，$s=\sqrt3$，每翼横向正号从竖墙向内，$x$ 是从该墙量起的横距，$w=(y-1/2)/s$。用 $K$ 指极限孔，$D=\max_K|w|,\ R=\max_K(|x-1/2|+|w|)$，
$$
 X=1/2-.98R,\qquad
 \mathcal D=\{0<x<X-|w|,\ |w|<D\},\qquad
                    I_u=\int_{\mathcal D}(1/2-x)u\,dx\,dw .
$$
$u\ge0$ 在这一区域。因孔关于对角线对称，横支撑为 $sD$，而 $R>2D$，所以 $[0,X]$ 还有固定外部余量。

选 $\kappa<\theta<1/9$，$\lambda=m^{-\theta}$。对任意充分小的固定 $\omega>0$，按 SameTransfer §§2–5 取 $a_*=D_m+\omega$ 及 [CapTrace (3)](CapTrace.md) 的目标场 $(\tilde u,\tilde v)$。$D_m$ 是当次源孔半高。取对称的两条目标格排 $w=\pm a$，$a=D_m+\omega/2+O(1/m)$，步长 $h=1/(2m)$。路及 $L,U,S_\pi$ 用 [WallRoutes §1](WallRoutes.md)，取此 $X$ 和这张目标场。

**定理 1。** 若对某个固定 $0\le c<1$，沿上述构造有无穷多次每条下上口近墙路线都满足
$$
      (1-c)(L-U)\le\lambda/4+c S_\pi
                        \quad(x_0+x_1<2a),                        \tag{2}
$$
则 $(1-c)I_u\le C\omega^2$，常数与 $\omega,c$ 无关。因此若 $I_u>0$，对每个固定 $0<c<1$，任意充分小的固定 $\omega$ 和相应构造中所有充分大的 $m$，必有一条路线满足
$$
 \boxed{\quad x_0+x_1<2a,\qquad d_0=L-U>\frac{\lambda}{4(1-c)},
                   \qquad 0\le S_\pi<\frac{1-c}c\,d_0 .\quad}     \tag{3}
$$
可先使 $c\uparrow1$，再逐一选 $\omega\downarrow0$ 和充分大的 $m$，使 $d_0/\lambda\to\infty,\ S_\pi/d_0\to0$。不保证 $d_0$ 本身有正极限。任何这类口对还满足 WallRoutes (7)–(8)，特别在最近中央的格排，从 $2a$ 起直至 $X$ 有 $2\tilde u\ge d_0$。

**推论 2。** 若对固定 $c<1$ 可沿 $\omega\downarrow0$ 反复满足定理的全路条件，则在该翼 $\mathcal D$ 上 $u=0$ 几乎处处。若另有 [WingTraces §1](WingTraces.md) 的实际平衡条件，本翼所有 $|w|<D$ 的横功都为零。反之，有正量横功的翼一定有 (3)。

确实，对每个 $|t|<D$，WingTraces 的 $x_t=1/2-R-|t|<X-|t|$，取无原子的截断 $x_t<L_*<X-|t|$。两侧宏观横移迹在 $[0,L_*]$ 内都是零，连墙处的内侧极限也为零，故该文 (2) 适用，即使法向截力有奇异部分。用 [LinePower (5)](LinePower.md) 后的可数线结论和 WingTraces 的支撑及墙端结论求和即可。这里不包括两条 $|w|=D$，也没有去掉斜向功。

## 2. 改格后检查每类邻步

以左翼为例。取任意固定 $0<\omega<D/100$ 充分小。在 $[0,X+3h], |w|\le a$，所有格位齐全，$\tilde u\ge0$，端排横移为零。确实 [CapTrace §1](CapTrace.md) 在此直接读墙侧相似缩放或外侧标量，横向单调从连续墙值开始，对短排首列也成立。该矩形上场一致有界，强 $L^1$ 收敛到 $(u,v)$。为此在略大固定孔外紧集用 SameTransfer 的零缺数组结论和 [CollarScale §§1、3](CollarScale.md) 的镜像卷积。插值或格胞延拓的差趋零，由相邻差平方和 $O(m)$。有界场卷积、反射以及趋于恒等的两种仿射读数都保留强极限，可先用连续函数逼近。取样误差至多 $C/(m\delta^3)=o(1)$，覆盖 $|w|=D_m-10\delta$ 交接处的单排另用有界性。

在 SameTransfer (5) 之前改场。中带 $w\le-a$ 的所有 $\tilde v$ 减 $\zeta=\lambda/8$，$w\ge a$ 的所有 $\tilde v$ 加 $\zeta$。两边都包括整排。其余只在 WallRoutes (1) 内取 $\tilde u'=c\tilde u$ 和引理 1 的 $\tilde v'$。条件 (2) 正是该引理 (3)。外点之间的新阶梯单调，改场后仍有 CapTrace (3)。两端接头各支出至多 $g\lambda/8$，可由 $\lambda g/2-o(\lambda g)$ 支付。

再施加 SameTransfer (5)–(6)。斜步上的附加项自身投影非负。横步扣宽的分界在 $|w|\ge D_m-10\delta$ 处满足 $|x-1/2|\le 2\omega+10\delta+O(h)$，与所改菱形有固定距离。故该处原来的 $10g$ 高差论证不变，整排加常数不影响它。其余横步用新单调性。墙上横值不变，菱形内新位移 $O(g)$，其余处仍为 $o(1)$，所以墙和非邻步均合格。右翼反射时先在场的水平分量改号，改完再还原，(6) 的扣宽仍用原方向。

## 3. 得分收回横移的费用

把势的两分量都乘 $1-b$，记
$$
 A=(1-b)|\partial_x V_{1-b}|,\qquad B=(1-b)|\partial_y V_{1-b}|.
$$
等价于取满方形势减孔势的梯度分量模。以下给一个也适合第七宽度的粗界。$D<.0016,\ a<1.01D,\ \sqrt{b/\pi}\le.0026$ 对充分大的网成立。孔势 Hessian 的范数至多 $2\pi\sqrt{b/\pi}<.017$，用以所测点为心的等面积圆盘上逆距积分。满方形势 $\partial_{xx}$ 为
$$
             \int_0^1\left(\frac{x}{\sqrt{x^2+(y-t)^2}}
              +\frac{1-x}{\sqrt{(1-x)^2+(y-t)^2}}\right)dt .
$$
它在 $[1/\sqrt2,2]$ 内，且当 $x,y\in[.4,.6]$ 时至少 $2\cdot .4/\sqrt{.4^2+.6^2}$。竖向同理。由对称性 $B\le 2s|w|,\ A\ge .68(1/2-x)$，中心小方块可用 $1.09$ 代替 $.68$。用 $1/2-x\ge .98R>1.96 D$，在全菱形上得
$$
             sA-B\ge .08(1/2-x),\qquad
             sA-B\ge .27\quad(1/8\le x\le1/4).                  \tag{4}
$$
中心小方块以外用 $1/2-x\ge .1$。常数 $1.09$ 有余量，因为 $2\cdot .4/\sqrt{.52}-.017>1.09$。

用权 $2h^2$ 对菱形求和，记为 $\int_h$。由 WallRoutes (4)，在 (5) 的公因子 $1-\lambda$ 之前，以 $\tilde v_{\rm in}$ 表示向内高度，则新旧两场的原损失减新损失至少为
$$
           (1-c)\left(\int_h(sA-B)\tilde u -\int_h B H\right).
$$
每排在 $0\le x<kh$ 的宽度按 $2h$ 计至多 $2kh$，且
$$
        M_j\le 9\sum_{1/8\le x\le1/4}2h\,\tilde u(x,w_j)
$$
由横向单调及 $3a<1/8$。按两个半边分别交换求和，得
$$
      \int_h B H\le 2s a\cdot32(a+h)\cdot9
                     \int_{h,\,1/8\le x\le1/4}\tilde u .
$$
系数小于 $.004$。结合 (4)，总收回至少 $.07(1-c)\int_h(1/2-x)\tilde u$。端排至中带接头处的整体微移只花 $o(1)$。

由 [MovingTest 定理 2](MovingTest.md) 和 SameTransfer §5，与未改构造相比，可在 (1) 的右迹损失上界中再扣去上述收回量乘 $sG/(\alpha(1-b))$ 的极限下界。具体地，用 $W_0$ 及辅助孔的源下界不变，目标积分只在上述区域改变，$dx\,dy=s\,dx\,dw$，$mg\to G$，改场在固定紧集有界，故势与划格误差为 $o(1)$。未改两端积分比较的误差为 $C\omega^2+o_\omega(1)$。纵向多取的 $D<|w|<D+\omega/2$ 即使略去也不减下界。目标点数是 $n$，新能量 $(1-3\lambda)E>E-m^{-\kappa}$，正好可用 (1)，得 $(1-c)I_u\le C'\omega^2$。$\square$

**未排除的机制。** 门槛 (3) 与小于任何常数的反序仍相容。它比只看两端高度多要求一条沿途近乎取等的路。若想把这条路与实际竖力混同，还要另证它在原网受力，更不能把比较网的能量退让当作原物理间距下的改进。

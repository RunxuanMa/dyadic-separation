# 保持外部得分的跨点数修补

固定 [WindowSum](WindowSum.md) 的充分小正孔面积紧带，允许略微扩大，令
$$
 c_0\le mg\le .51,\qquad
 1/10<\kappa<\gamma<1/6,\qquad
 \delta=m^{-\gamma},\quad \rho=\delta^2,\qquad
        N=n-r_m,\quad r_m=\lceil C_*m^2\delta\rceil .
$$
常数 $C_*$ 固定充分大。沿用 [MovingTest](MovingTest.md) 的 $K,K',L,L',\mathfrak l$。这里 $E\in[1.28,1.31]$，可随 $m,n$ 变化，$K$ 按 $n,\ell=m-Eg^2/2$ 取，$K'$ 按 $N,m$ 取。

**定理 1**　若 $X$ 是任意 $n$ 点闭约束可行构型，$d\le D_0$，则沿取出外部格轴序和缺数组的子列有
$$
 \boxed{\quad
   \mathfrak l_N^+(E-2m^{-\kappa})+\sum_D q_D L_*(z_D)
             \le \frac{F_n(1/m)-S_\ell(X)}n+o(1).
 \quad}                                                           \tag{1}
$$
可取任意有限个固定外部组，包括墙、角。特别地，闭值全局最优者在 $d\le D_0$ 时一致有
$$
              \mathfrak l_N^+(E-2m^{-\kappa})
                                  \le \mathfrak l_n(E)+o(1).      \tag{2}
$$
如果两端差趋零，则每个固定外部紧集上均有完整的局部匹配，物理误差 $O_{\rm loc}(1/m)$，允许每个构型各自定向。这里比较从各自真实 $F(1/m)$ 起算的损失，未搬移任何一个跳点。

## 1. 域和竖移

由 MovingTest (3) 可先固定 $C_*$ 使
$$
                  K+B(0,1000\delta)\subset K'.
$$
各方向的增量也是 $O(\delta)$，上界常数可依赖 $C_*$。在 $Q$ 中用 $(x,w)$ 坐标，$w=(y-1/2)/\sqrt3$，$\xi=x-1/2$。记 $D=\max_K|w|,\ R=\max_K(|\xi|+|w|)$，取一支撑点 $(p,q)$（相对中心，第二坐标为 $w$）使 $p+q=R$，$p,q>0$，$q<D$。在紧带上这些严格关系有一致余量，见 [ThresholdMotion §2](ThresholdMotion.md) 及孔边严格凸性和光滑性。由反射和凸性，半宽、半高 $p,q$ 的矩形在 $K$ 中。

取任意充分小的固定 $\omega>0$，$a_0=D+\omega$。取 [WedgeRows](WedgeRows.md) 的 $\eta,\lambda,b,\widehat\sigma$，实际目标边长为 $\widehat\ell=m-\widehat\sigma$，格奇偶性按目标点数在 $1/m$ 的闭值最优者选取。源端的轴序可先变换到这个坐标系。两带按 WedgeRows 引理 2 构造。中带是两末排之间的所有排，不含末排。只取
$$
                   \operatorname{dist}((x,y),K)\ge80\delta
$$
的标号，$x=i/(2m),\ w=j/(2m)-k/(4m)$。这样目标外部及向 $K'$ 内伸展至少 $100m\delta$ 物理厚度的全部标号都在网中。末排和接头在 $|w|=a_0+O(1/m)$ 附近，不受删点影响。

取 [SmoothStrip 引理 1](SmoothStrip.md) 的场 $(U_c,V_c)$，中带基准位移（向上记竖移）为
$$
           \big(bg U_c,\ bg V_c+S_-+.03\lambda g\big).             \tag{3}
$$
所有中带格邻步都在该引理的可用范围，故基准位移沿原邻步的投影增量非负。与下半末排相接时，暂扣除 WedgeRows (5) 的 $g I_{ij}(\lambda V_{ij}+h_j)$，基准竖移满足接头所需余量，因该文 (2) 和 $V_c\ge V_0$。与上半相接时，从新上墙计算，基准向内位移为
$$
             g-\widehat\sigma-bgV_c-S_--.03\lambda g .
$$
源上半卷积向内高度是 $1-\sigma/g-V_0$。故除去 $bg$ 乘这个量及 $S_+$ 后的余额至少
$$
              \lambda g+b\sigma-\widehat\sigma
                     -.95\lambda g-o(\lambda g)>0 ,
$$
由 SmoothStrip (3) 与 WedgeRows (6)。这也覆盖了 $o(\delta)$ 的接口比较误差。两接头附近 $U_c=0$。

## 2. 两个扩张区域各自的用途

对 $L>q_0>0$ 定义一对阶梯函数
$$
 \begin{array}{c|cc}
               &J(L,q_0)&A(L,q_0)\\ \hline
 w\le-q_0&\mathbf1_{|\xi|\le L+w}&\mathbf1_{\xi\ge-(L+w)}\\
 |w|<q_0&0&\mathbf1_{\xi\ge0}\\
 w\ge q_0&-\mathbf1_{|\xi|\le L-w}&\mathbf1_{\xi\ge-(L-w)} .
 \end{array}
$$
本篇两种用法为
$$
             J_1=J(R+4\delta,q),\qquad
             (J_2,A_2)=(J,A)(D+2\omega,D-\omega).
$$
第一种的半宽、半高 $p+4\delta,q$ 的矩形及其定宽格邻域在删除区内。第二种的矩形为 $3\omega,D-\omega$。它在 $K$ 内且有固定余量，因顶部在 $\xi=0$ 处切线水平，$C^2$ 界一致，$|\xi|\le3\omega$ 处高度至少 $D-O(\omega^2)$。以下先令 $m\to\infty$，再让 $\omega$ 减小。

给 (3) 增加
$$
                 (-\widehat\sigma A_2,\ g H_1 J_1+10g J_2),
             \qquad H_1=C_\omega\lambda m^{2\eta}=o(1),           \tag{4}
$$
常数使 $H_1$ 至少为 [WedgeRows (5)](WedgeRows.md) 中括号的上界。原末排的 $I=1$ 标号与中带接合时，它的所有向内邻点都在相应的 $|J_1|=1$ 区域，因为原来 $l\le R+2\delta$，新旧排位置只差 $O(\rho)$。这样 (4) 足够支付先前扣除的项，两侧方向均正确。横移至多 $\widehat\sigma$，故 WedgeRows 引理 2 的接头条件成立。

在中带向上斜步上，每个 $J$ 都不减。下段的半宽每排增加一个斜步的横长，上段反过来，在换式处矩形已删且有缓冲。因此 $A_2$ 改变时 $J_2$ 必增加，额外竖移足以补偿该步的横向投影。这里的半宽在两段上都至少为 $\omega-O(1/m)$，排端不会一步越过整个区域。若 $A_2$ 不变，投影已有所需符号。水平步上 $A_2$ 不变时新横距至少一。$A_2$ 改变时必有 $|\Delta J_2|=1$，新横距至少 $1-\widehat\sigma$，竖距至少 $(10-o(1))g$，因为 SmoothStrip 给 $|\Delta V_c|=o(1)$ 且 $H_1=o(1)$。所以所有原邻步均分离。中带两墙的横移分别为零与 $-\widehat\sigma$，$U_c$ 在每个从墙起的保留横段单调不减，非墙标号也有至少半格的原余量。其余墙条件及非邻点由位移 $O_\omega(g\delta^{-2})=o(1)$ 直接成立。

## 3. 得分误差

记新网除以 $g$ 的位移为 $Z$。两外带有
$$
      \int_{\{|w|\ge a_0\}} |Z-\phi_\rho*W|=o(1)
$$
（在 $Q$ 内），由 WedgeRows 引理 2 和固定余量区 $L^1$ 紧性，取子列后卷积亦趋于同一极限。中带在 $Q\setminus K'$ 中先只用 (3)，由 SmoothStrip (2)、MovingTest (4)、$b\to1$，同一误差为 $o(1)$。按标号采样并延拓的另加误差由导数 $o(m)$ 控制；边缘 $O(1/m)$ 带可用 $O_\omega(\delta^{-2})$ 上界。式 (4) 中除 $J_2$ 以外都是一致 $o(1)$ 的归一化位移。中带 $J_2$ 的支撑在两块高至多 $2\omega+O(1/m)$、宽至多 $6\omega$ 的区域内。因而
$$
      \int_{Q\setminus K'}|Z-\phi_\rho*W|
                              \le C\omega^2+o_\omega(1).          \tag{5}
$$
$C$ 与 $\omega$ 无关。向孔内额外保留的网也在 SmoothStrip 定义域内，(2) 的 $L^1$ 界及外带有界性给全网 $m^{-2}\sum|Z_P|=O_\omega(1)$。

目标能量为 $(1-m^{-\kappa})E>E-2m^{-\kappa}$，故可用于 (1) 的严格右迹。以 MovingTest (2) 估计目标，再以该文 (1) 估计源端，按 (5) 只损失 $C'\omega^2+o_\omega(1)$。左、右两个原得分和指定缺数组与 $\omega$ 无关，先固定它们的子列，再为任一固定 $\omega$ 进一步抽取。令 $\omega\downarrow0$ 即得 (1)。若 (2) 无法一致成立，沿反例子列取极限即矛盾。

若差趋零，则 (1) 的每个固定外部缺数为零。用 [BoundedScore §4、§6](BoundedScore.md) 的零缺数组重排与 [NoBubbles](NoBubbles.md)，如 BulkComparison §4 末段，得完整匹配及 $O_{\rm loc}(1/m)$ 物理位移。按任意固定阈值取反例子列时，原先标记的大误差组只有有限多个，零缺数组在极限中恢复整格，故不可能漏掉一列无 $o(1)$ 匹配的构型。这也说明结论对任意选择的最优者均适用。$\square$

**边界。** 目标点数相差 $\asymp m^{2-\gamma}$，既非相邻点数，也不改变同一 $n$ 的可行集。这里没有假设实际构型可从 $X$ 连续变到重造的网。要得到高压力时的完整匹配，仍须证明损失差小。

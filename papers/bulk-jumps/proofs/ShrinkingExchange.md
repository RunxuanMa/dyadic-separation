# 趋零孔中的逐点交换

本篇允许点数超过体容量。缺位量以体容量加两类墙的表面项为基准。主要结论是有界得分亏损下，一个点的边际值有次线性于边长的误差。这个结论也用于同一间距上不同点数之间的真跳传递，见 [ShrinkingTransfer](ShrinkingTransfer.md)。

## 1. 记号与结论

单位方形 $Q=[0,1]^2$，中心 $c$，间距 $1/\ell$，$\ell\to\infty$。写
$$
 s=\sqrt3,\quad \alpha=s/2,\quad c_s=1+1/s,\quad L=\ell^2/\alpha,\quad
 u=L+c_s\ell-n,\quad b=1-u/L,\quad r=\sqrt{1-b}.
$$
假设
$$
                 u/\ell^{2/3}\to\infty,\qquad u=o(\ell^2).        \tag{1}
$$
特别地，$b$ 与通常的面积参数 $\alpha n/\ell^2$ 相差 $c_s\alpha/\ell$。取 [WeightedSurface](../../paths/WeightedSurface.md) 的连续问题
$$
 R_b=\mathbf1_{H_b}dx,\quad H_b=\{V_b>\tau_b\},\quad
 V_b=V_{R_b/b},\quad f_b=(V_b-\tau_b)_+ .
$$
对任意测度 $\xi$，$V_\xi$ 是其距离势，$\mathcal E(\xi)=\int V_\xi\,d\xi$。墙测度取
$$
 D_W=\tfrac12(ds_{y=0}+ds_{y=1})+
                \tfrac1{2s}(ds_{x=0}+ds_{x=1}).
$$
允许交换横竖。引入总质量恰为 $n$ 的参照测度和得分
$$
 M_n=L R_b+\ell D_W,\qquad G_n=\tfrac12\mathcal E(M_n),\qquad
 P_n= L b\,\tau_b+\ell V_{D_W}(c),\qquad
 \delta=\ell^{-1/3}+r\log(2/r).                                   \tag{2}
$$
$G_n,P_n$ 都与轴序无关。下文用 $F_n^\diamond$ 表示闭最优或严格右迹在 $1/\ell$ 的值，严格右迹要求非空。用 $Y$ 表示达到该值的点集，右迹情形取严格可行者的极限。若 $Z$ 为一组点，记 $[Z]=\sum_{z\in Z}\delta_z$。

**定理 1**　给定 $C_0$，若 $G_n-F_n^\diamond\le C_0\ell^2$，则对每个这种全局最优者一致有
$$
 \begin{split}
   \min_{x\in Y} V_{[Y]}(x)&=P_n+O(\ell\delta),\\
   \exists\,z\in Q,\quad \operatorname{dist}(z,Y)>1/\ell,\quad
                         V_{[Y]}(z)&=P_n+O(\ell\delta).            \tag{3}
 \end{split}
$$
用同一严格性约定，有
$$
       F_{n+1}^\diamond-F_n^\diamond
               =P_n+O(\ell\delta)
               =G_{n+1}-G_n+O(\ell\delta).                        \tag{4}
$$
$n-1$ 到 $n$ 也有同式。在 $u\asymp\ell$ 时误差为 $O(\ell^{2/3})$。若 $\ell$ 为正错配网格附近的边长，以下证明也不使用错配符号。

令 $K_b=Q\setminus H_b$。每个这种 $Y$ 均避开
$$
                 \{V_b<\tau_b-C\delta/\ell\}.                     \tag{5}
$$
特别地，最近点到方心的距离为 $(1+o(1))\sqrt{u/\pi L}$。在 $u\asymp\ell$ 时，这一物理半径为 $\asymp\sqrt\ell$。此处 $\delta/\ell=o(r^2)$ 直接由 (1) 得到。只凭一般弱收敛不能推出这种相对孔径。

## 2. 参照项及基础估计

这些估计也适用于得分 $S(Y)\ge G_n-C_0\ell^2$ 的任意可行者。令 $P=V_{[Y]}$。以下 $O$ 常数可依赖 $C_0$。

**引理 2**　有 $S(Y)\le G_n+C\ell^2$ 对所有可行者成立。在上述下界下，任意饱和补全的带权几何缺陷满足
$$
 \sum_{\rm added} f_b+\sum_T\eta_T f_b(z_T)
               +\sum_{Y}(\tau_b-V_b)_+\le C.                      \tag{6}
$$
其中 $z_T$ 是内三角形重心的单位坐标，$\eta_T$ 是其物理最大边长减一。两类墙步的异常长度和总误差有界。进一步
$$
 \operatorname{Lip}(P-Lb V_b)\le C\ell,\qquad
 P(c)=Lb V_b(c)+\ell V_{D_W}(c)+O\big(\ell(r+\ell^{-1/2})\big).     \tag{7}
$$

**证明。** 记 $\rho=R_b/b,\ B_b=\int_{\rm 一边}f_b$。对 $[Y]-n\rho$ 用条件负定性，
$$
 S(Y)\le \tfrac12 n^2\mathcal E(\rho)
        +n\left(\sum_Y f_b-\sum_Y(\tau_b-V_b)_+-n\int f_b\,d\rho\right).
$$
由 [WeightedSurface 定理 1](../../paths/WeightedSurface.md)，第一项势和至多 $L\int f_b+c_s\ell B_b+C$，并可扣除常数倍的几何缺陷。因 $n-Lb=c_s\ell$，不含负项的表达式为
$$
 \tfrac12 n^2\mathcal E(\rho)
       +n\ell\left(\int V_b\,dD_W-c_s\mathcal E(\rho)\right)+O(n)
                        = G_n+O(n).
$$
这证明 (6) 及墙结论。必要时对墙作 $O(\ell^{-4})$ 的一般位置扰动，只在求积时使用，势级集的计数可将切线缓冲加宽一个物理单位。

记 $z(x)=\ell(V_b(x)-\tau_b)$。$V_b$ 的 Hessian 一致有界、正定，且在趋向中心的邻域上一致趋于 $H I$，$H=2\log(1+\sqrt2)$。见 WeightedSurface 第 1 节及 [VacancyProfile 第 1 节](VacancyProfile.md)。故近中心的势带满足
$$
           L\,|\{a<z\le d\}|\asymp\ell(d-a)                        \tag{8}
$$
只要 $a\ge z(c),\ d> a,\ d_+/\ell=o(1)$。从中心沿射线用极坐标，径向导数与半径可比即可。又 $-z(c)\asymp\ell r^2\asymp u/\ell$。等势线为凸曲线，$z\le R$ 的周长为 $O(r+\sqrt{R/\ell})$，$R\ge0,\ R=o(\ell)$。

在 $K_b$ 内的站点至多 $C\ell$ 个。$z<-1$ 用 (6)，$-1\le z\le0$ 用 (8) 和边界胞计数。取 [VacancyWindow 引理 2](VacancyWindow.md) 的截断胞摊开，每点质量摊到以其为心半径 $1/(\sqrt3\ell)$ 内的互不交面积 $1/L$ 的子集上。所得密度与 $L\mathbf1_{H_b}$ 的总变差为 $O(\ell)$，因进入孔及越出正方形的质量为 $O(\ell)$，两总质量相差 $c_s\ell$。对单位方向核，摊开的误差在半径 $O(1/\ell)$ 内为 $O(1)$，远处以 $C/(\ell |x-y|)$ 求和为 $O(\ell)$。这证明 (7) 第一式。

为证中心值，取 $d_0=C_1(r+\ell^{-1/2})$，$C_1$ 足够大。用光滑截断把 $|x-c|$ 分为内外两项，外项 $\phi$ 在半径 $d_0$ 内消失，在 $2d_0$ 外等于原函数，$|\nabla\phi|\le C$，$|D^2\phi|\le C/d_0$。内项的点和与 $L R_b$ 积分之差为 $O(\ell d_0)$，用摊开、总变差及支撑加宽后至多 $O(\ell^2d_0^2)$ 个点即可。

对外项用 [VacancyWindow (4)](VacancyWindow.md) 的角权计数证明，说明带权误差。在 $\phi$ 的支撑上 $f_b\gg |x-c|^2$，故补点及面积超额乘 $\phi$ 的总费用 $O(1/d_0)$，因为 $d_T=4|T|/s-1\le C\eta_T$，这里面积为物理面积。以角权平均换成面积积分的单片误差为 $O(\ell^{-2}/d_0+\eta_T/\ell)$。只需计入 $|z_T-c|\ge d_0/2$，其 $\sum\eta_T=O(1/d_0^2)$。墙步的总误差有界。于是
$$
           \sum_Y\phi=L\int_Q\phi+\ell\int\phi\,dD_W+O(1/d_0).
$$
其中 $1/d_0\le C\ell d_0$，且第一积分可限于 $H_b$。证得 (7)。$\square$

## 3. 一层中的严格换点

以下取全局最优者。对 $R>0$ 写
$$
 A_R=\{z\le R\},\quad r_R=r+\sqrt{R/\ell},\quad
 p_R=\#(Y\cap A_R),\quad M(a,R)=L|\{a<z\le R\}|,\quad
 e_R=p_R-M(0,R).
$$
只用 $R=o(\ell)$。分离和摊开或凸边界胞给出
$$
  \#\{x\in Y:a<z(x)\le R\}\le M(a,R)+C\ell r_R
                                \qquad (z(c)\le a\le R).          \tag{9}
$$
确实两个边界的 $O(1/\ell)$ 管面积为 $O(r_R/\ell+\ell^{-2})$。对单条等势线也有 $O(\ell r_R)$ 个站点。

**引理 3**　设 $R\gg\delta$，其中常数可以是任意固定正常数。若
$$
 |e_R|\le B\ell\delta,\qquad R\ge C_2 B\delta,\qquad B\ge1,       \tag{10}
$$
$C_2$ 充分大，$B$ 预先固定，则
$$
             -C\ell r_R\le e_{R/2}-e_R\le C\ell r_R .             \tag{11}
$$
这里 $C$ 与 $B$ 无关。使用范围为 $R\le R_0=(r+\ell^{-1/3})^{-1}$，在此范围 $r_R\le 2(r+\ell^{-1/3})\le C\delta$。可取 $\ell$ 足够大，所需大小可依赖 $B$。

**证明。** 由 (9) 有 (11) 的下边。令 $Y_0=Y\cap A_R,\ p=p_R$，则 $p=O(\ell R)$。在 $A_R$ 内距边界大于 $2/\ell$ 的部分铺间距 $(1+\ell^{-2})/\ell$ 的三角格。在任何 $\{a<z\le R\}$ 中，所得点数为
$$
                         M(a,R)+O(\ell r_R).                       \tag{12}
$$
证明是对两个凸子水平集作基本胞计数，扣除边带并计入格距调整。总容量 $M(0,R)+u+O(\ell r_R)$，而 $\ell\delta=o(u)$，由 (1) 及 $r=\sqrt{\alpha u}/\ell$。故由 (10) 足以放入 $p$ 个。取格中 $z$ 最高的 $p$ 个作为 $Z$，令
$$
                 \xi=[Z]-[Y_0],\qquad Y'=(Y\setminus Y_0)\cup Z .
$$
新点与保留点、新点之间都有严格余量。因此 $Y'$ 在原闭约束或右迹下可用。对右迹只需把 $Y$ 用严格近似列逼近并保留对应点，新点可原样加入。零质量差给
$$
        0\ge S(Y')-S(Y)=\int P\,d\xi+\tfrac12\mathcal E(\xi).      \tag{13}
$$

这里需要优于 $O(p^2 r_R)$ 的估计，因为起始 $R$ 可以趋于无穷。我们有
$$
       \sup_{\operatorname{Lip}(\psi)\le1}
                  \left|\int\psi\,d\xi\right|\le C\ell r_R.        \tag{14}
$$
可令 $\psi(c)=0$。$Y_0$ 如引理 2 摊开后，与 $L\mathbf1_{\{0<z\le R\}}$ 相差总变差 $O(\ell)$，这是全局摊开估计在 $A_R$ 上的限制再加 $O(\ell r_R)$ 个切边单元。$Z$ 用规则基本胞摊开。由 (10)、(12)，在 $\{0<z\le R\}$ 内少占或在外多占的质量为 $O(B\ell\delta+\ell r_R)=O(\ell)$，常数可与 $B$ 无关，因固定 $B$ 后 $B\delta\le1$。相关位置的 $|\psi|\le C r_R$。两次摊开本身的总费用 $O(p/\ell)=O(R)\le O(\ell r_R)$。证得 (14)。

由 (14) 对距离核逐点使用，$|\mathcal E(\xi)|\le C p\ell r_R$。同样由 (7) 有
$$
       \left|\int(P-Lb V_b)\,d\xi\right|\le C p\ell r_R ,
$$
这里直接在 $A_R$ 上用振幅及 $\|\xi\|_{\rm TV}\le 2p$。在 (13) 中以 $Lb/\ell\asymp\ell$ 相除，得
$$
                  \int z\,d\xi\le C\ell R r_R .                   \tag{15}
$$

令 $C_Y(a)$ 和 $C_Z(a)$ 分别为 $Y_0$ 和 $Z$ 中 $z>a$ 的点数。由 (9)、(12)
$$
 C_Z(a)\ge \min(p,M(a,R))-C\ell r_R,\qquad
 C_Y(a)\le \min(p,M(a,R))+C\ell r_R .
$$
当 $a\le-C_3B\delta$ 时 $C_Z(a)=p$，取 $C_3$ 充分大，依据 (8)、(10)、(12)，且 $-z(c)/\delta\to\infty$。故 $C_Z-C_Y$ 的负部积分为 $O(\ell Rr_R)$，因为可能为负的区间长度为 $O(R)$。对 $R/4\le a\le R/2$，由 (8)、(10) 和 $C_2$ 充分大有 $p\ge M(a,R)$。将 $(a,R]$ 分为 $(a,R/2]$ 及 $(R/2,R]$，在前段用 (9)，后段实际点数恰为 $p_R-p_{R/2}$。于是
$$
               C_Z(a)-C_Y(a)\ge e_{R/2}-e_R-C\ell r_R .
$$
积分并用 $\int(C_Z-C_Y)\,da=\int z\,d\xi$ 和 (15)，证明 (11)。$\square$

## 4. 从远处到孔边

起始高度取 $R_0=(r+\ell^{-1/3})^{-1}$。有
$$
                   |e_{R_0}|\le C\ell(r+\ell^{-1/3}).              \tag{16}
$$
事实上在 $z>R_0$ 部分按 [WeightedSurface (2)](../../paths/WeightedSurface.md) 直接作指示函数的角权计数。与等势线相交或物理距离有界的三角形及胞只有 $O(\ell r_{R_0})$ 个，因而可逐个付有界代价。外部完整三角形的角权和正好为一，面积超额及补点总数由 (6) 至多 $C\ell/R_0$。四墙均为外部，墙项为 $c_s\ell+O(1)$。故外部点数为
$$
          L|Q\setminus A_{R_0}|+c_s\ell+O(\ell/R_0+\ell r_{R_0}).
$$
由 $n=Lb+c_s\ell$ 得 (16)。

令 $R_j=2^{-j}R_0$，只走到 $R_j\asymp\delta$。沿途
$$
  \sum_j r_{R_j}
        \le C\left(r\log(2/r)+\sqrt{R_0/\ell}\right)\le C'\delta, \tag{17}
$$
因为 $R_0/\delta\le C/r^2$。先由 (16)、(17) 和引理 3 的绝对常数选 $B$，大于起始误差及可累积误差除以 $\ell\delta$ 之和的两倍。再选固定 $C_4\ge C_2B$ 充分大。递推到最后一个 $C_4\delta\le R_j<2C_4\delta$，归纳有 $|e_{R_j}|\le B\ell\delta$。取 $C_4$ 使 (8) 的 $M(0,R_j)>2B\ell\delta$，便得到
$$
              1\le p_{R_j}\le C\ell\delta .                       \tag{18}
$$
这一步运用最优性控制不同层之间的额外亏损。若只把 (16) 直接用到很低的高度，其 $\ell/R$ 项不够用。

## 5. 一点插入、删除和孔径

由 (18)，$z\le0$ 的点至多 $C\ell\delta$ 个。在
$$
                     -2A\delta<z<-A\delta
$$
中可选一个与 $Y$ 全体点距离严格超过 $1/\ell$ 的位置 $w$。确实 $-z(c)/\delta\to\infty$，此带面积由 (8) 至少为 $c_1 A\delta/\ell$。其 $1/\ell$ 邻域中的站点有 $z\le0$，因为该处 $|\nabla V_b|=O(r+\ell^{-1})$，取固定 $A$ 足够大即可。它们的闭圆盘总面积至多 $C\pi\delta/\ell$，不能覆盖整个带。

由 (7)，在 $A_{R_j}$ 上一致有
$$
                 P(x)=P_n+(Lb/\ell)z(x)+O(\ell\delta).            \tag{19}
$$
这里 $r+\sqrt{\delta/\ell}+\ell^{-1/2}=O(\delta)$。故 $P(w)=P_n+O(\ell\delta)$。用 $w$ 替换任一 $x\in Y$ 保持闭约束或严格右迹，其收益为 $P(w)-P(x)-|w-x|$。最优性给 $P(x)\ge P_n-O(\ell\delta)$，从而 (5) 成立。由 (18)、(19) 另有至少一点满足反向界。这证明 (3)。将 $V_b$ 在中心用二阶式展开，$D^2 V_b\to H I$ 在所需小盘上一致，$|K_b|=r^2=u/L$，(5) 和 (18) 给出最近点半径结论。

## 6. 边际得分和参照项增量

当 $b,b'$ 接近一时，
$$
 \|R_{b'}-R_b\|_{\rm TV}
        +\|V_{b'}-V_b\|_\infty+|\tau_{b'}-\tau_b|
                        \le C|b'-b| .                             \tag{20}
$$
可用 [MidpointResponse 第 1 节](MidpointResponse.md) 的差值论证。取 $W_b=b V_b,\ \lambda_b=b\tau_b,\ \eta=R_{b'}-R_b,\ d=b'-b$， $A=\|\eta\|_{\rm TV}$。近中心势带面积的双向线性估计在 (8) 的单位势尺度一直到最小值都成立。因此先换势再换面积有 $|\lambda_b-\lambda_{b'}|\le C(A+|d|)$。两个阈值的符号给
$$
      c A^2\le\int[(W_{b'}-\lambda_{b'})-(W_b-\lambda_b)]\,d\eta
              =\mathcal E(\eta)-d(\lambda_{b'}-\lambda_b).
$$
这里左端下界由势带面积上界把 $A$ 中至少一半留在离阈值 $cA$ 以外得到。对 $\eta-d\delta_c$ 用条件负定性即得 (20)。

取 $n'=n\pm1,\ b'=b\pm1/L$。$M_{n'}-M_n=L(R_{b'}-R_b)$ 总质量为 $\pm1$，总变差 $O(1)$，支撑在 $|V_b-\tau_b|\le C/L$，且 $|x-c|=O(r+\ell^{-1})$。所以
$$
 G_{n'}-G_n
     =\int (Lb V_b+\ell V_{D_W})\,d(M_{n'}-M_n)+O(1)
     =\pm P_n+O(1+\ell r),\qquad P_{n'}-P_n=O(1).                 \tag{21}
$$
在 $Y$ 插入 (3) 的 $w$ 或删去 $P(x)$ 最小的点，得
$$
                  F_{n'}^\diamond\ge F_n^\diamond
                                      \pm P_n-O(\ell\delta).
$$
插入保证严格分离余量，删除保留右迹，这也保证新点数的问题非空。由 (21)，新点数满足定理 1 的假设，亏损上界常数可取 $C_0+1$。从新最优者作反向交换，得到 (4)。$\square$

**条件说明。** 本文的 $u$ 是实数，可以与相应完整网的缺位量相差 $O(1)$。没有假定最优者能补成整网。证明只使用分离、全局最优性和有界得分亏损，未假定接触平衡或排高表达到极值。若 $u=O(\ell^{2/3})$，起始截面误差可能大于全部缺位量，(12) 的严格插入余量尚未建立。


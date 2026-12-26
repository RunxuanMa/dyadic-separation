# 只考察贴墙窄带内的接触路

这篇札记问一个更局部的问题。若没有真跳跃，且最优构型没有通过同分切换大量改变贴墙点的位置，能否只靠中央空盘边缘的运动解释最优值变化？

答案是否定的。对长度为 17 的每个区间，我们给出四面墙合计以及指定一面墙的运动下界。四面墙合计时可以只用宽度 $0.07$ 的贴墙带。论证不需要中央有完整接触圈，也不需要求平衡荷载。

## 1. 一个适用于其他权函数的全局比较

沿用[中央空盘](CentralChains.md)和[全局换点](SurfaceExchange.md)的记号。$\delta=n^{-1/2}$，$\alpha=\sqrt3/2$，$t=(1-L\delta)\delta/\sqrt\alpha$，$U$ 为均匀距离势，$h=U-U(0)$。给定 $I=[a,b]\subset[10,2000]$，$b-a=17$。由[快速转动积分](RotationBudget.md)第 2 节，存在 $b'\in[b-H_3,b]$，使得在 $b'$ 处闭约束最优者达到该节的改进下界，其中

$$
H_3=3/(2\sqrt\alpha),\qquad G_3=0.134052498637\ldots .
$$

这个 $b'$ 只由点数和区间决定。令 $\ell=b'-a\ge17-H_3$。取固定的连续分段仿射函数 $f$，用有限条直线分区，且在方形上 $0\le f\le C_f h$。写
$\overline f=\int_Q f$，$Y_f(X)=n^{-1/2}\sum_i f(x_i)$。则任意两个端点闭约束最优者都满足

$$
\boxed{\quad
Y_f(X_{b'})-Y_f(X_a)\ge 2\ell\,\overline f-C_fG_3-O_f(\delta).
\quad} \tag{1}
$$

事实上对空缺与越界测度 $\nu_t,\sigma_t$ 定义

$$
D_t(f)=\frac{\alpha}{2}\int_{\partial Q} f\,ds
       -\int f\,d\sigma_t+\int f\,d\nu_t .
$$

将 $f$ 用最近点投影延至方形外。[全局换点](SurfaceExchange.md)式 (4) 对 $f$ 仍有 $O_f(t^2)$ 误差。离折线和方形边界超过 $t$ 的点直接用一阶矩估计，其余点数 $O_f(1/t)$，每个胞元误差 $O_f(t^3)$。该估计对包含角点的折线也成立。故

$$
Y_f(X)=\sqrt n\,\overline f+2L\overline f+
\frac1{\sqrt\alpha}\left(\frac\alpha2\int_{\partial Q} f\,ds-D_t(f)\right)
+O_f(\delta).
$$

同一展开对 $h$ 成立。由沿墙计数上界，$D_t(f)\ge-O_f(t)$，并且 $D_t(C_fh-f)\ge-O_f(t)$。后者使用非负墙权 $C_fh-f$，每段墙内该权分段凸，每个超水平集是有界个区间的并。只在投影回墙后使用非负性即可。比较 $b'$ 处的点阵下界与 $h$ 的展开，得 $D_t(h)\le\sqrt\alpha G_3+O(\delta)$。于是 $b'$ 处 $D_t(f)\le C_f\sqrt\alpha G_3+O_f(\delta)$。与 $a$ 处的下界相减即得 (1)。

## 2. 贴墙权函数与常数

任选一面墙或四面墙，记所选墙数为 $k=1$ 或 $4$。每面墙的外法向为 $\nu$，$d_\nu(x)=1/2-\nu\cdot x$。取 $0<w\le1/4$，令

$$
f(x)=\sum_\nu (w-d_\nu(x))_+,\qquad
\overline f=kw^2/2 .
$$

可用 $C_f=4w/c_k$，其中 $c_1=0.71$，$c_4=0.61$。先注意对 $0\le z\le1/2$ 有 $(w-1/2+z)_+\le4w z^2$，因为在正的区间右边减左边递减至零。故四面合计 $f(x)\le 4w|x|^2$，一面时至多 $4w(\nu\cdot x)^2$。

为证明 $h$ 的下界，对单位向量 $e$ 写 $x=se$。在 $0\le s\le1/2$，用正方形内切圆盘给[中央空盘二次界](SurfaceExchange.md)第 5.1 节的径向公式作下界。沿与 $e$ 成角 $\theta$ 的射线，盘内长度至少为
$-s\cos\theta+\sqrt{1/4-s^2\sin^2\theta}$。乘 $\sin^2\theta$ 积分，第一项为零。因此

$$
e^\top D^2 U(se)e\ge \pi\sqrt{1/4-s^2}.
$$

在 $s>1/2$ 处只用凸性。沿线段两次积分，对 $0<|x|\le R_0$ 得

$$
\frac{h(x)}{|x|^2}\ge
\pi\int_0^1(1-z)\sqrt{(1/4-R_0^2 z^2)_+}\,dz.
$$

取 $R_0=1/\sqrt2$，右边为 $\frac\pi2(\frac\pi{4\sqrt2}-\frac16)>0.61$。在单轴上取 $R_0=1/2$，得 $\frac\pi2(\frac\pi4-\frac13)>0.71$。将点的另一坐标改为零不会增大 $U$，故单墙常数也成立。

## 3. 接触路在窄带内的运动

沿正则最优分支，对每面选定墙及每个 $d_\nu(x_i)<w$ 的点，从它沿 $\nu$ 投影严格增加的接触路走到该墙。已在墙上的点用空路。这样的路一定存在。事实上，$g_i\cdot\nu>0$ 由[外围转动](ExteriorRotation.md)式 (2) 和 $w\le1/4$ 得到。若未贴该墙又没有朝它前进的接触边，单独将点沿 $\nu$ 略移，所有接触都不缩短，也不会离开方形，得分严格增加，矛盾。有限图上重复选择即可，整条路都在原窄带内。

按行进方向写各边为 $t u_e$，令 $s_e=\nu\cdot u_e>0$，$\omega_e=d\theta_e/d\log t$。定义带符号的量

$$
T_{i,\nu}=\sum_{e\in P_{i,\nu}} t\,(\nu\cdot u_e^\perp)\omega_e,
\qquad
T(L)=\frac1n\sum_{\nu,i:\ d_\nu(x_i)<w} T_{i,\nu}.
$$

因为 $d_\nu(x_i)=\sum t s_e$，对 $\log t$ 求导即有
$\frac{d}{d\log t}d_\nu(x_i)=d_\nu(x_i)+T_{i,\nu}$。所以有符号和与路径选择无关。若站点恒在带的内边界，则它的权函数恒为零，不计入上述和。由此得到

$$
\frac{dY_f}{dL}
=\frac{1}{1-L\delta}\left(\frac1n\sum_{\nu,i:\ d_\nu(x_i)<w}d_\nu(x_i)+T(L)\right),
\qquad
\frac1n\sum_{\nu,i:\ d_\nu(x_i)<w}d_\nu(x_i)=\overline f+O_w(\delta).
$$

最后一式按胞元摊开比较，带边界的 $O(t)$ 邻域含 $O(nt)$ 个点，其余点的距离权是 Lipschitz 函数。

在 $[a,b']$ 上任选有限分段解析最优分支。记 $A_f$ 为各处 $Y_f$ 随 $L$ 增加的正跳幅之和，内部点比较左右极限，$a$ 和 $b'$ 也将选定的闭约束端点值与相邻极限作比较。包括同分切换。$Y_f$ 的跳跃不一定是 $F_n$ 的跳跃。若存在连续选择，可以取 $A_f=0$。结合 (1)，得

$$
\boxed{\quad A_f+\int_a^{b'}\frac{T(L)}{1-L\delta}\,dL
\ge \ell\,\overline f-C_fG_3-O_w(\delta).\quad} \tag{2}
$$

例如 $k=4,w=0.03$ 时右边大于 $0.0013$，$k=1,w=0.1$ 时右边大于 $0.0014$。这是末端权值、基准平移和接触转角间的比较，不需要角速度本身在分支端点有界。

## 4. 检验偏离法线的角度和转速

若一条边与该墙法线夹角至多 $30^\circ$，且 $|\omega_e|\le1$，则 $(\nu\cdot u_e^\perp)\omega_e\le s_e/\sqrt3$。因此令

$$
R_{i,\nu}=\min_{P_{i,\nu}}\sum_{e\in P_{i,\nu}}
 t\left((\nu\cdot u_e^\perp)\omega_e-s_e/\sqrt3\right)_+,
\quad
R(L)=\frac1n\sum_{\nu,i:\ d_\nu(x_i)<w}R_{i,\nu}.
$$

对每条路都有 $T_{i,\nu}\le d_\nu(x_i)/\sqrt3+R_{i,\nu}$，因为有符号和不依赖选路。由 (2) 得

$$
\boxed{\quad A_f+\int_a^{b'}\frac{R(L)}{1-L\delta}\,dL
\ge(1-1/\sqrt3)(17-H_3)\frac{kw^2}{2}
        -\frac{4w}{c_k}G_3-O_w(\delta).\quad} \tag{3}
$$

四面合计取 $w=0.07$，得严格大于 $0.0022$ 的下界。只取任意指定的一面墙，$w=1/4$，得严格大于 $0.0144$ 的下界。因此在连续最优选择下，四面墙的 $7\%$ 窄带中必有正则位置、某面墙及某个带内点，使它的**每条**向该墙单调前进的接触路都含有一条边，偏离墙法线超过 $30^\circ$ 或角速度绝对值超过 1。若带内点都能沿不超过 $30^\circ$ 的边到达该墙，此时必出现快速转动。对于不连续的最优选择，式 (3) 明确保留了切换代价。

**与真跳跃的关系。** 即使没有真跳跃，两套同分构型也可能有不同的 $Y_f$。如能在一列长度 17 的区间上，反设无真跳跃后选出使 (3) 左边低于相应下界的最优分支，就能证明无穷多个点数发生真跳跃。目前没有证明这种选择必然存在。式 (3) 也允许角速度不快而路径接近墙的切向。数值余量见[有理检查](../../scripts/check_central_chains.py)。本文为解析论证。

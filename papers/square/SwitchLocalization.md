# 将同分切换的主要代价限制在两条中央窄带

[外围转动](ExteriorRotation.md)用辅助函数消去了中央接触边的角速度，代价中还包含同分切换时全方形的点位变化。本篇将每次切换的主要代价写成两条宽 $2r$ 的中央窄带内一个权值的**正增量**。其余部分每次至多为 $O(n^{-3/4})$。当两条带内的点集保持不变时，不论其余点怎样重排，主项均为零。最后还可用同一间距的空缺面积表示这个主项。

## 1. 结果和适用范围

取 $Q=[-1/2,1/2]^2$，$\delta=n^{-1/2}$，$\rho=n^{-1/4}$，$r=M\rho$，$M$ 为固定正常数，例如 $40$。写 $\alpha=\sqrt3/2$，$t=(1-L\delta)\delta/\sqrt\alpha$，$I=[a,b]\subset[10,2000]$，$b-a=17$。正则开段上选择解析全局最优分支及平衡荷载，采用[外围转动](ExteriorRotation.md)第 1、4 节的有限分割、总真跳幅 $j_n(I)$、截断外围积分 $H(I)$ 及常数 $\zeta=0.00507863969\ldots$。其中 $j_n(I)$ 按 $n^{3/2}$ 归一化，$H(I)$ 不含两端都在 $[-r,r]^2$ 的接触边。

记 $m$ 为 $Q$ 上的面积测度，$V_\gamma(x)=\int|x-y|\,d\gamma(y)$，$U=V_m$，$\mu_X=n^{-1}\sum_i\delta_{x_i}$。定义

$$
\begin{aligned}
\mathcal B_d&=\{x:\min(|x_1|,|x_2|)\le d\},\\
x^r&=(\max(|x_1|,r),\max(|x_2|,r)),\\
w(x)&=U(x^r)-U(x),\qquad W(X)=\sqrt n\int w\,d\mu_X .
\end{aligned}
$$

$w$ 支撑在 $\mathcal B_r$ 内。以下取充分大的 $n$，特别是 $8r<1/2$。设 $X_s,Y_s$ 分别为按 $L$ 增加方向在 $s\in(a,b)$ 的左右极限构型，忽略仅相差重编号或正方形对称的切换。以下 $\sum_s$ 同时包括内部同分切换与真跳跃，无需对任一侧重新选点。

**定理。** 存在仅依赖固定参数的常数 $C$，使

$$
\boxed{\quad
 j_n(I)+H(I)+2\sum_s\big(W(Y_s)-W(X_s)\big)_+
       +C\sum_s e(X_s,Y_s)+C\rho\ \ge\ \zeta .
\quad} \tag{1}
$$

每次都可取 $e(X,Y)=r\delta=M n^{-3/4}$。还可用更小的量。对任一方形对称及标号匹配，记 $D=n^{-1}\sum_i |x_i-y_i|$，$D_d$ 只计至少一端在 $\mathcal B_d$ 内的配对，分母仍为 $n$。可取

$$
e(X,Y)=\min\left\{r\delta,\
\inf_{\text{对称、匹配}}\min\left(D,\
\inf_{8r\le d\le 1/2}\left[D_d+\frac rd D\right]\right)\right\}. \tag{2}
$$

同一次选择中前后的切换还可相互抵消。式 (1) 中的 $\sum_s(W(Y_s)-W(X_s))_+$ 可以换成

$$
\mathscr W(I)=\max_{a\le c\le b}\sum_{a<s<c}\big(W(Y_s)-W(X_s)\big).
$$

这里先作有符号求和，再取所有起点为 $a$ 的子区间中的最大值，空和为零。

式 (1) 是对任意给定分支选择的估计。若 $H(I)\le0.005$ 且没有真跳跃，则中央权值的正增量之和与余项之和至少有一个不能任意小。特别地，若每次同分切换都有 $W(Y_s)\le W(X_s)$，则必须有 $\Omega(n^{3/4})$ 次这样的切换。原来的逐次 $O(\delta)$ 估计在同样的外围假设下给出 $\Omega(\sqrt n)$ 次。本文没有假定或证明同分切换一般满足这个单向条件。

## 2. 保持面积的局部重采样

下面估计对整个窗口内的任意可行构型都成立。写 $\mu=\mu_X$，$\sigma=\mu-m$。由[全局换点](SurfaceExchange.md)第 2 节，可将各站点均摊到半径 $t/\sqrt3$ 内面积 $\alpha t^2$ 的互不重叠子胞元上。所得概率测度 $\nu$ 的密度有统一上界，$\|\nu-m\|_{\rm TV}=O(\delta)$，摊开的距离为 $O(\delta)$。这里总变差取变差测度的质量。任一固定倍 $r$ 宽的中央坐标带中只有 $O(nr)$ 个站点。因而对支撑在 $\mathcal B_{2r}$ 的 Lipschitz 函数 $f$，

$$
\left|\int f\,d\sigma\right|
 \le C\delta\big(r\operatorname{Lip}(f)+\|f\|_\infty\big). \tag{3}
$$

第一项只需摊开离支撑 $O(\delta)$ 内的点，第二项比较 $\nu$ 和 $m$。所有涉及外扩的函数只需定义在 $[-1,1]^2$ 上。

选偶的 $C^1$ 函数 $\varphi$，在 $[-r,r]$ 上为 1，在 $[-2r,2r]$ 外为 0，介于 0 和 1 之间，且 $|\varphi'|\le C/r$。例如在过渡段取 $1-3z^2+2z^3$，其中 $z=|x|/r-1$。对每个坐标 $x$ 独立地以概率 $\varphi(x)$ 重新抽取该坐标，新坐标的密度为 $\varphi/\int\varphi$，否则保持原值。以 $K$ 表示这个转换，$Kf$ 为转换后函数的期望，$\gamma K$ 为转换后的测度。两个坐标各自保持一维 Lebesgue 测度，因为重新分配的总质量正是 $\int\varphi$。所以 $mK=m$，扩大到 $[-1,1]^2$ 后也保持该方形的面积测度。

$K$ 在 $\mathcal B_{2r}$ 外不改变点，且移动距离至多 $C r$。对任一 Lipschitz 函数 $f$，

$$
\operatorname{Lip}(Kf)\le C\operatorname{Lip}(f),\qquad
\|(1-K)f\|_\infty\le C r\operatorname{Lip}(f). \tag{4}
$$

第一式可逐个坐标证明。对距离不超过 $r$ 的两个输入，同用一个均匀随机数决定是否重采，并共用同一重采值。重采状态不同的概率至多为 $C/r$ 乘输入距离，此时输出间距为 $O(r)$。状态相同不会增大距离。较远的输入用各次移动不超过 $Cr$ 即可。

**势的梯度。** 有

$$
\operatorname{Lip}(V_\sigma)+\operatorname{Lip}(V_{\sigma K})\le C\delta. \tag{5}
$$

为同时处理原子，定义方向核 $b(z)=z/|z|$，$b(0)=0$。这两个有符号测度与 $b$ 的卷积在每个观测点也都有 $C\delta$ 上界。事实上，把 $\mu,\nu$ 的摊开耦合按上段方式同步转换。只有 $O(r)$ 质量的点对可能遇到重采区。给定这种点对，任一坐标重采状态不同的概率至多为 $C\delta/r$，所以总共只有 $O(\delta)$ 的质量需要用方向差至多 2。其余点对距离仍为 $O(\delta)$，以转换后的胞元点 $y$ 作基准，方向差至多为 $C\delta/|x-y|$，其中 $x$ 是观测点。因 $K$ 保持面积，$\nu K$ 的密度仍有统一上界，平均倒距离也有统一上界。最后用 $\|\nu K-m\|_{\rm TV}\le\|\nu-m\|_{\rm TV}$。不经过转换同样证明原测度的估计。$\mu$ 和 $\mu K$ 都只有有限多个原子，对其他点可在积分号下求导，沿线段积分即得 (5)。

## 3. 保留带外点对作用的辅助函数

记 $\mathcal E(\gamma)=\iint |x-y|\,d\gamma(x)d\gamma(y)$，$D_0=\mathcal E(m)$，$S$ 为无序距离和。极化给出精确等式

$$
S(X)=n\sum_i U(x_i)-n^2D_0/2+n^2\mathcal E(\sigma)/2.
$$

在最后一项中保留重采后的测度，定义

$$
\begin{aligned}
\Phi(X)&=n\sum_i U(x_i^r)-n^2D_0/2+n^2\mathcal E(\sigma K)/2,\\
Z(X)&=(S(X)-\Phi(X))/n^{3/2}=-W(X)+E(X),\\
E(X)&=\tfrac{\sqrt n}{2}\big(\mathcal E(\sigma)-\mathcal E(\sigma K)\big).
\end{aligned} \tag{6}
$$

这个修改使误差只由带内发生的重采引起。确切地，

$$
|E(X)|\le C r\delta,\qquad
|W(X)-\sqrt n\int w\,dm|\le C\delta . \tag{7}
$$

对第一式，极化得到
$2E(X)/\sqrt n=\int(1-K)V_{\sigma+\sigma K}\,d\sigma$。
用 (4)、(5)，被积函数支撑在 $\mathcal B_{2r}$，上界为 $Cr\delta$，Lipschitz 常数为 $C\delta$，代入 (3) 即得。对第二式，由 $U$ 的坐标反射对称及梯度 Lipschitz 性，$\|w\|_\infty\le Cr^2$，$\operatorname{Lip}(w)\le Cr$，再用 (3) 和 $r^2=M^2\delta$。

**沿分支求导。** 写 $\widehat g_{i,k}=\partial_{x_{i,k}}\Phi$，$g_{i,k}=\partial_{x_{i,k}}S$。在坐标恒等于 $\pm r$ 时把相应偏导系数取零，孤立穿越点再作分割。则

$$
\widehat g_{i,k}=0\quad(|x_{i,k}|\le r),\qquad
0\le \widehat g_{i,k}/g_{i,k}\le 1+C\rho
\quad(|x_{i,k}|>r). \tag{8}
$$

先看 (6) 中 $\Phi$ 的二次项。将第 $k$ 坐标写成 $z$。令 $\xi$ 为从 $x_i$ 的另一坐标重采后的结果（含保留原值的情形），$\chi$ 为按密度 $\varphi/\int\varphi$ 独立抽取的值，写 $V=V_{\sigma K}$，$B=b*(\sigma K)$。二次项对 $z=x_{i,k}$ 的偏导除以 $n$ 等于

$$
(1-\varphi(z))\,\mathbb E[B_k(z,\xi)]
 +\varphi'(z)\,\mathbb E[V(\chi,\xi)-V(z,\xi)] .
$$

这里 $(z,\xi)$ 按坐标 $k$ 在前书写。为验证此式，将点对的两次独立重采按每一坐标是否保留分开，逐项对概率和坐标求导。只要至少有一次重采，点对重合事件的概率为零。两次都不重采时，异标号点对距离非零，自身点对距离恒为零，故上述约定给出正确的总导数。距离差商有界，概率导数也有固定 $n$ 下的界，允许积分下求导。由对称性两侧导数相加抵消因子 $1/2$。对输入坐标的运动项用第 2 节方向核上界，概率变化项用 $|\varphi'|\le C/r$ 乘以 (5) 给出的 $O(r\delta)$ 势差。因此整个偏导系数为 $O(\delta)$，在 $|x_{i,k}|\le r$ 时该坐标必重采，系数为零。

再看 $U(x_i^r)$。在 $|x_{i,k}|>r$ 时，其偏导与 $x_{i,k}$ 同号，绝对值介于 $c|x_{i,k}|$ 和 $|\partial_k U(x_i)|$ 之间，见[外围转动](ExteriorRotation.md)第 2、3 节。由 (5)，$g_{i,k}/n=\partial_k U(x_i)+O(\delta)$。因 $\delta/r=O(\rho)$，即得 (8)。$\Phi,S,Z$ 都是固定 $n$ 下构型的 Lipschitz 函数。各条半代数最优分支在参数开段上的弧长有限，因为各坐标有界且只有有限个单调段。因此沿分支的函数变差有限，端点可取反常积分。

## 4. 只在中央窄带记录主要切换量

沿正则段令 $P=n^{-3/2}dS/dL$，$\widehat P=n^{-3/2}d\Phi/dL$，取固定于窗口内的 $\lambda=1+C\rho$，使 (8) 的上界为 $\lambda$。对 $\Phi/\lambda$ 应用[外围转动](ExteriorRotation.md)第 4 节的路径论证。该步只用中央坐标带内偏导为零，带外偏导与得分偏导之比在 $[0,1]$ 内。故同样的外围被积函数 $H(L)$ 满足

$$
2\widehat P/\lambda\le 2q_0+P+H(L)+O(\delta),
\qquad q_0=0.134286850133\ldots .
$$

利用 $Z'=P-\widehat P$ 可得

$$
P-2q_0\le 2Z'+\lambda H(L)+O(\rho)(1+P).
$$

由于 $P\ge0$，由[全局换点](SurfaceExchange.md)式 (1) 的两端比较，$\int_I P\,dL=O(1)$。取[外围转动](ExteriorRotation.md)第 5 节的 $b'\in[a,b]$，有 $j_n([a,b'])+\int_a^{b'}(P-2q_0)\,dL\ge\zeta-O(\delta)$。逐段积分时外端点的 $Z$ 之差由 (7) 控制，内点只需加上各次 $Z(X_s)-Z(Y_s)$ 的正部。故

$$
j_n(I)+\lambda H(I)+2\sum_s (Z(X_s)-Z(Y_s))_++C\rho\ge\zeta.
$$

除以 $\lambda$，用非负性放大左端各项，再把 $\zeta-\zeta/\lambda=O(\rho)$ 计入误差。由 (6)、(7)，得 (1) 的逐次 $r\delta$ 版本。这里 $Z$ 的符号决定了只需计入沿 $L$ 增加时 $W$ 的上升。若在积分时先保留全部内点的符号，则 $W$ 的贡献恰是 $\sum_{a<s<b'}(W(Y_s)-W(X_s))$，它至多为 $\mathscr W(I)$。对 $E$ 的贡献仍逐项取绝对值，即得第 1 节提出的加强。

## 5. 按实际搬动位置改进余项

对切换的两个极限构型写 $\gamma=(\mu_X+\mu_Y)/2-m$。极化 (6) 得

$$
E(Y)-E(X)=\sqrt n\int T\,d(\mu_Y-\mu_X),\qquad
T=V_\gamma-K V_{\gamma K}.
$$

由 (4)、(5)，$\operatorname{Lip}(T)\le C\delta$，得到 $C D$ 的上界。由于 $K$ 与正方形的反射及交换坐标可交换，$E$ 和 $W$ 的值在这些变换下不变。故可先对一个构型作对称变换，再重新计算 $\gamma,T$ 并匹配。

设 $8r\le d\le1/2$，两点 $x,y$ 都在 $\mathcal B_d$ 外。证明

$$
|T(x)-T(y)|\le C\delta(r/d)|x-y| . \tag{9}
$$

在 $\mathcal B_{2r}$ 外 $T(z)=V_{\gamma-\gamma K}(z)$。因而
$T(z)=\int (1-K)_u|z-u|\,d\gamma(u)$。由 (3)、(4)，$|T(z)|\le Cr\delta$，这就处理了 $|x-y|\ge d/2$ 的情形。其余情形线段上每点 $z$ 都在 $\mathcal B_{d/2}$ 外。求导后可把方向核换成 $(z-u)/\max(|z-u|,d/4)$，因为只有 $\mathcal B_{2r}$ 内的点及其重采位置有贡献，两者到 $z$ 的距离至少为 $d/4$。新核的 Lipschitz 常数为 $O(1/d)$，再用 (3)、(4)，得 $|\nabla T(z)|\le C r\delta/d$。沿线段积分即得 (9)。

对其余点对用全局 Lipschitz 上界即可。这证明 $|E(Y)-E(X)|\le C e(X,Y)$，从而 (1)、(2) 同时成立。

**与全局搬动距离的比较。** 由 (7) 及 $w$ 的支撑和 Lipschitz 界，主项的单次正增量至多为 $C\min\{\delta,\rho^{-1}D_r\}$。故 (1) 每次的两项合起来也受[外围转动](ExteriorRotation.md)第 5.2 节的 $C d_*(X,Y)$ 控制。新上界有两种直接改进。

- 若每次切换只在 $\mathcal B_r$ 外搬动，主项恒为零，余项至多 $C\min(r\delta,D)$。即使全局搬动距离达到 $\delta$ 量级，单次上界也降为 $O(n^{-3/4})$。
- 若搬动都在某一固定 $d>0$ 的 $\mathcal B_d$ 外，新上界至多 $C_d\rho\min(\delta,D)$。例如每次只在四个角部小方块内换点，则允许的累计平均搬动距离可达 $o(n^{1/4})$ 而总费用仍为 $o(1)$。

这两种假设都只涉及分支的左右极限，不要求两次切换之间的轨迹避开中央带。

## 6. 用空缺面积表示中央权值的变化

在同一实际间距 $t$，为每个构型选第 2 节的子胞元，记并集为 $V_X$，令 $\nu_{t,X}=t^{-1}\mathbf1_{Q\setminus V_X}\,dx$。此处的 $\nu_{t,X}$ 是空缺测度，与第 2 节的摊开概率测度不同。对任意一对切换构型，

$$
W(Y)-W(X)=
\frac{1}{\alpha t\sqrt n}\int w\,d(\nu_{t,X}-\nu_{t,Y})+O(r\delta). \tag{10}
$$

为证此式，先估计 $\alpha t^2\sum_i w(x_i)$ 与 $\int_{V_X}w$ 的差。在四条直线 $x_k=\pm r$ 的 $O(t)$ 邻域，只有 $O(nt)$ 个站点，每个胞元误差 $O(rt^3)$。其余站点只需考虑离支撑 $O(t)$ 以内的 $O(nr)$ 个。在每个光滑区域 $w$ 的梯度为 $O(r)$ 且梯度 Lipschitz 常数有统一上界。由[全局换点](SurfaceExchange.md)第 2 节各子胞元相对于站点的一阶矩范数之和为 $O(t^2)$，泰勒余项每胞元 $O(t^4)$，故总误差为 $O(rt^2)$。越出方形的部分只有面积 $O(rt)$ 能遇到支撑，乘以 $\|w\|_\infty=O(r^2)$ 得 $O(r^3t)=O(rt^2)$。因而

$$
\alpha t^2\sum_i w(x_i)=\int_Qw\,dx-t\int w\,d\nu_{t,X}+O(rt^2).
$$

在同一间距相减并除以 $\alpha t^2\sqrt n$ 即得 (10)。所以 (1) 的主项还可改成两条中央带内加权空缺量的正下降，使用此替换时每次预留 $C r\delta$ 的误差。这个表达式本身没有给出所有切换的空缺量下降总和的上界。

若在无穷多个点数上能取到区间及最优分支，使 $H(I)\le0.005$、$\mathscr W(I)$ 及式 (1) 的余项之和均为 $o(1)$，则这些点数中所有充分大的点数均有真跳跃。证明中也可仅对同分切换验证后两项条件，再反设区间内无真跳跃。当前未证明这样的无穷子列存在。本文是解析证明，未作 Lean 形式化。

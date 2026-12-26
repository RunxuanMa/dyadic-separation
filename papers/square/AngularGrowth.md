# 中央空盘扩张迫使接触角速度增长或最优构型切换

考虑单位正方形 $Q=[-1/2,1/2]^2$ 内的最大无序距离和 $F_n(t)$。记

$$
 \alpha=\sqrt3/2,\quad\delta=n^{-1/2},\quad\rho=n^{-1/4},\quad
 t=t_n(L)=(1-L\delta)\delta/\sqrt\alpha.
$$

取任意长度 17 的 $I=[a,b]\subset[10,2000]$。在正则开段上任选分段解析最优分支和可测选取的非负平衡荷载，采用[接触转角](ContactRotation.md)的记号
$p=-tF_n'(t)/n^2$，$a_e=t w_e/n^2$，$\sum_e a_e=p$，$\omega_e=d\theta_e/d\log t$。对充分大的 $n$，$p\ge c>0$ 且 $\int_Ip\,dL=O(1)$，见[快速转动积分](RotationBudget.md)第 1 节。可分段半代数地选择荷载。若给定连续的最优点集选择，[有限分支定理](../polytopes/SeparationPolytopes.pdf)允许将各分支相遇的位置加入分割。不同点集在剩下的开段上互异，连续选择在每段只能跟随一条分支。

## 1. 结论

在两端取相邻分支的极限。用 $X_j,Y_j$ 表示沿 $L$ 增加时各次内部切换前后的极限，允许得分跳跃和同分切换，忽略方形对称与置换。令 $N$ 为这些切换的次数。定义归一化空盘面积和有符号的切换总增量

$$
 A(X)=\pi\min_i|x_i|^2/\delta,\qquad
 \Sigma=\sum_{j=1}^N\big(A(Y_j)-A(X_j)\big).
$$

对固定 $6<q\le\infty$，取角速度的荷载加权幂平均

$$
 B_q=\left(\frac{\sum_e a_e(1+|\omega_e|)^q}{p}\right)^{1/q},\qquad
 B_\infty=1+\max_{e:a_e>0}|\omega_e|.
$$

**定理。** 令 $\Gamma=34-16/\sqrt\alpha-2\sqrt\alpha=14.94567\ldots$。若沿一列点数 $N=o(n^{1/4}/\log n)$ 且 $\Sigma\le\Gamma-\varepsilon$，其中 $\varepsilon>0$ 固定，则

$$
 \boxed{\quad
 \|B_q\|_{L^2(I)}\ge c_{q,\varepsilon}\,
 n^{(q-6)/(8(3q-2))} .\quad} \tag{1}
$$

$q=\infty$ 时指数为 $1/24$。例如 $q=8$ 时指数为 $1/88$。特别地，若构型可以连续选择，则某处有正荷载的接触边满足 $|\omega_e|\ge c\,n^{1/24}$。这些结论不要求空盘边缘有连通的接触圈，也不要求接触边沿墙法向的投影远离零。

下面还证明，即便允许无穷大反常积分，满足 $B_q\le o(n^{(q-6)/(8(3q-2))})$ 的位置对特定中央环带计数的连续变化总贡献是 $o(1)$。该陈述不需要切换条件。第 5 节给出同时使用这两个结论时的注意事项。

## 2. 把站点速度和两轴路径流联系起来

令 $g_i=\nabla_i S$，$V_i=t\,dx_i/dt$，$u=(x_j-x_i)/t$。沿接触边

$$
 D_e=(V_j-V_i)/t=u+\omega_e u^\perp,\qquad
 d_e=1+|\omega_e|\ge |D_e|.
$$

下文对沿某一坐标递增的路径按需调换边的定向。流量均除以 $n^2$，故第 $k$ 轴在边上的流量为 $a_e|u_k|/t$。写 $x_{i,k}$ 为站点坐标。由[外围转动](ExteriorRotation.md)第 2 节的梯度估计，存在固定 $C_0,c>0$，在 $|x_{i,k}|>C_0t$ 时有

$$
 \operatorname{sgn}g_{i,k}=\operatorname{sgn}x_{i,k},\qquad
 |g_{i,k}|\ge c n|x_{i,k}|.
$$

将[跨墙流](ContactFlow.md)分解为有向路径。若某轴上的路径两端均为体力源汇，则整条路径被限制在 $|x_{i,k}|\le C_0t$ 内。此带有 $O(nt)$ 个站点，体力分量各为 $O(nt)$，故此类路径总流量为 $O(t^2)$，投影总长乘流量至多为 $O(t^3)$。其余路径至少有一个墙端，该端 $V_{i,k}=0$。记它们在每条边上的流量比例为 $l_{e,k}$，零流时取零。沿任一有墙端的路径 $P$ 有

$$
 \max_{i\in P}|V_{i,k}|^2\le
 \left(\sum_{e\in P}t d_e\right)^2
 \le \sum_{e\in P}t d_e^2/|u_k|,
$$

因为投影长度至多一。乘流量后按边的投影长度分摊最大值，得到

$$
 \sum_e a_e l_{e,k}u_k^2\max_{i\in e}|V_{i,k}|^2\le pB_q^2,\qquad
 \sum_e a_e(1-l_{e,k})u_k^2=O(t^3). \tag{2}
$$

投影为零的边从不出现在该轴路径的分母中。下文的常数可以依赖 $q$。

## 3. 截断矩的上界

设 $B=B_q$，$\gamma=2q/(q+2)$，$s=2\gamma$，$q=\infty$ 时 $\gamma=2$。于是 $3<s\le4$，$1/\gamma=1/2+1/q$。对任意截断高度 $H>0$，定义

$$
 f_i=\min(|V_{i,x}|,H),\quad M_e=\max_{i\in e}f_i,\quad
 T=\sum_e a_e M_e^\gamma,\qquad
 G=\frac1n\sum_{|x_{i,x}|>C_0t}|x_{i,x}| f_i^s.
$$

对上式也会交换两轴使用。先证

$$
 G\le C B^2 p^{2/q} T^{1-2/q}. \tag{3}
$$

在所计站点，体力对应的每条横向源路或汇路都有墙端。沿各路对 $f^\gamma$ 使用第 2 节的柯西估计，利用
$|f_i^\gamma-f_j^\gamma|\le\gamma M_e^{\gamma-1}t d_e$。按体力所占流量相加，每条路径至多从一个体力端计入。由梯度下界得
$G\le C\sum_e a_e M_e^{2\gamma-2}d_e^2$。用 Hölder 不等式和 $(2\gamma-2)/\gamma+2/q=1$，即为 (3)。

### 3.1 用纵向流控制横向速度

要证

$$
 T\le C\left(p B^{2\gamma}+(G\log n)^{1/2}+t\sqrt p B H^\gamma\right). \tag{4}
$$

按 $u_x^2+u_y^2=1$ 拆开 $T$。横向部分由 (2) 和 $\gamma\le2$，至多为 $p B^\gamma+C t^3H^\gamma$。纵向部分再分完整跨墙路径与其余路径。

先看非完整的纵向路径。每条路选一个体力端，将 $M_e^\gamma$ 与该端的 $f_i^\gamma$ 比较，差的绝对值至多为整路 $\sum_{e\in P}\gamma t M_e^{\gamma-1}d_e$。乘投影长度和流量后求和，得到这部分的上界

$$
 \frac1n\sum_i f_i^\gamma
 +C\sum_e a_e|u_y| M_e^{\gamma-1}d_e
 \le C\left(tH^\gamma+\sqrt{G\log n}
               + p^{1/\gamma}B T^{1-1/\gamma}\right).
$$

第一项利用各点的体力绝对值至多为 $n$，以及带外 $\langle |x_{i,x}|^{-1}\mathbf1_{|x_{i,x}|>C_0t}\rangle=O(\log n)$，这里带内项按零处理。该估计来自每条宽 $t$ 的竖带内只有 $O(nt)$ 点。最后一项用 Hölder 不等式及 $\gamma\le q$。

沿完整纵向路径由 $u_y=D_{e,y}-\omega_e u_x$ 得

$$
 \sum_{e\in P}t u_y M_e^\gamma
 =\sum_{e=ij\in P} M_e^\gamma(V_{j,y}-V_{i,y})
       -\sum_{e\in P}t\omega_e u_x M_e^\gamma .
$$

对第一项分部求和。两墙端 $V_y=0$，内部顶点两侧 $M_e^\gamma$ 的差可先各自减去该顶点的 $f_i^\gamma$。故按完整流量加权后的绝对值至多为

$$
 C\sum_e a_e l_{e,y}|u_y|\max_{i\in e}|V_{i,y}|
          M_e^{\gamma-1}d_e
 \le C p^{1/\gamma} B^2 T^{1-1/\gamma}. \tag{5}
$$

最后一步对三因子使用指数 $2,\gamma/(\gamma-1),q$ 和 (2)。第二项按完整流量加权后至多为
$\sum_e a_e |u_x u_y| M_e^\gamma d_e$。将它按横向比例 $l_{e,x}$ 分开。有墙端的部分取出一个 $M_e$ 与 $|u_x|$ 配对，再用 (2)，得到与 (5) 相同的上界。剩下部分至多为

$$
 H^\gamma
 \left(\sum_e a_e(1-l_{e,x})u_x^2\right)^{1/2}
 \left(\sum_e a_e d_e^2\right)^{1/2}
 \le C t^{3/2}\sqrt p B H^\gamma .
$$

合并并利用 $p\ge c$、$B\ge1$，将 $C p^{1/\gamma}B^2 T^{1-1/\gamma}$ 用 $T/2+C'pB^{2\gamma}$ 控制，即得 (4)。

### 3.2 从截断矩恢复环带上的实际速度

令 $D=B+\sqrt{\log n}$。代入 (3)，(4) 中含 $G$ 的项至多为
$C B p^{1/q}\sqrt{\log n}\,T^{1/2-1/q}$。用 Young 不等式吸收 $T/2$，剩下的项至多为
$C(B p^{1/q}\sqrt{\log n})^\gamma\le CpD^s$。故

$$
 T\le C\big(pD^s+t\sqrt p B H^\gamma\big).
$$

取 $H_0=(pD^{2s-2}/\rho^3)^{1/s}$。由于 $t=O(\rho^2)$ 及 $s=2\gamma$，当 $H=H_0$ 时第二项至多为 $C\rho^{1/2}pD^s$。于是对任意 $v\ge1$，取 $H=vH_0$，由 (3) 得

$$
 T\le CpD^s v^\gamma,\qquad
 G\le CpD^{2s-2} v^{s-2}. \tag{6}
$$

这里用了 $\gamma(1-2/q)=s-2$。

令 $r_i=\|x_i\|_\infty$，选达到最大绝对值的坐标 $k_i$。固定 $K\ge40$，考虑 $K\rho\le r_i\le2K\rho$ 的点，只占 $O_K(\rho^2)$ 的比例。所选坐标绝对值至少为 $K\rho>C_0t$。交换两轴分别用 (6)，其中 $H=vH_0$，得此环带内满足 $|V_{i,k_i}|\ge vH_0$ 的点数除以全体点数至多为

$$
 \frac{CpD^{2s-2}v^{s-2}}{\rho(vH_0)^s}=C\rho^2 v^{-2}.
$$

对高度从零积到 $H_0$ 使用整个环带的点数上界，此后用上式积分。于是

$$
 \frac1n\sum_{K\rho\le r_i\le2K\rho}|V_{i,k_i}|
 \le C_K\rho^2 H_0. \tag{7}
$$

特别地，没有将实际速度限制在某个有限高度。若有并列坐标，所选坐标可以逐段固定，孤立并列点不影响积分。

## 4. 同一个环带的位移下界

取 $K$ 为充分大的固定常数。令 $w(r)$ 在 $r\le K\rho$ 时为一，$r\ge2K\rho$ 时为零，中间线性插值。定义

$$
 Z(X)=\delta^{-1}\left(\int_Q w(\|x\|_\infty)\,dx-\frac1n\sum_i w(r_i)\right).
$$

对窗口内的闭约束与右迹最优者一致有

$$
 Z(X)=A(X)+O_K(\rho\log n). \tag{8}
$$

事实上，将站点质量摊到[全局换点](SurfaceExchange.md)中的子胞元上。只有 $O_K(\rho^2)$ 的质量涉及支撑，位移至多 $Ct$，因此在 $Z$ 上的误差为 $O_K(\rho)$。把胞元密度由 $1/(n\alpha t^2)$ 换成 $1$，再损失 $O_K(\delta)$。取[中央空缺估计](HoleRate.md)中的固定大 $M$，令 $K$ 足够大使 $D_{M\sqrt t}$ 落在 $w=1$ 的区域内。由该文式 (1)，此盘内空缺面积为 $\pi\min_i|x_i|^2+O(t^{3/2}\log(1/t))$。支撑内此盘以外的空缺面积至多为 $O_K(t\rho)$，由[空盘运输](HoleTransport.md)式 (2) 直接得到。除以 $\delta$ 即得 (8)。

由[空盘半径](CentralChains.md)式 (1) 得 $Z(X_b)-Z(X_a)\ge\Gamma-o(1)$。沿正则段求导，利用 $dx_i/dL=-\delta V_i/(1-L\delta)$ 和 (7)，有

$$
 |Z'(L)|\le C\rho H_0
   =C\rho^{1-3/s} p^{1/s}\left(B_q+\sqrt{\log n}\right)^{2-2/s}.
$$

故对任意可测的正则位置集合 $E\subset I$，由 Hölder 不等式和 $\int_I p=O(1)$，

$$
 \boxed{\quad
 \int_E |Z'|\,dL\le C_q\rho^{1-3/s}
 \left(\|B_q\|_{L^2(E)}+\sqrt{\log n}\right)^{2-2/s}.\quad} \tag{9}
$$

这也证明了第 1 节中关于慢速位置的结论，因为
$(1-3/s)/(4(2-2/s))=(q-6)/(8(3q-2))>0$。

## 5. 计入切换及其对跳跃问题的含义

各分支半代数且有界，沿分支的 $Z$ 有限变差，可从内部积分至端点。定义
$\Sigma_Z=\sum_j(Z(Y_j)-Z(X_j))$，有

$$
 \Gamma-o(1)\le
 \Sigma_Z+\int_{I\ {\text{正则}}} |Z'|\,dL,\qquad
 |\Sigma_Z-\Sigma|\le C N\rho\log n. \tag{10}
$$

第一个不等式由分段求和得到，第二个来自 (8)。在第 1 节的假设下，正则积分至少为 $\varepsilon-o(1)$。代入 (9)，得到 (1)。若直接有 $\Sigma_Z\le\Gamma-\varepsilon$，可以省去对 $N$ 的要求。

还有一个按实际搬动距离计量的版本。令 $\mathcal S_2$ 为各次切换时最小均方根位移之和，见[端点位移](RadialMotion.md)。切换前后至少一端落在 $r_i\le2K\rho$ 的匹配只占 $O_K(\rho^2)$。由 $w$ 的 Lipschitz 界与柯西不等式，$|\Sigma_Z|\le C_K\mathcal S_2/\delta$。故 $\mathcal S_2=o(\delta)$ 也足以推出 (1)。

特别地，对 $\theta_q=(q-6)/(8(3q-2))$（$\theta_\infty=1/24$），若不存在真跳跃且 $\Sigma_Z\le\Gamma-\varepsilon$，则对任意 $b_n=o(n^{\theta_q})$，正则位置 $B_q>b_n$ 上的 $Z'$ **有符号积分**至少为 $\varepsilon-o(1)$。这是因为其余正则位置的绝对贡献由 (9) 趋于零，切换按 (10) 扣除。该说法即使 $B_q$ 在某些分支端点附近不平方可积也成立。

本篇控制的是中央环带计数的变化。得分下降的[转角积分](ProjectionGap.md)还含有两个坐标的跨墙比例之差，因而两种积分有不同权重。高速边是否能承担足够的得分下降，以及同分切换的累计贡献有多大，都是需要另证的问题。本文给出解析证明，未作 Lean 形式化。

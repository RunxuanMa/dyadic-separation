# 两轴跨墙流的兼容性与快速转动的积分

沿用[快速转动积分](RotationBudget.md)的记号。$Q=[-1/2,1/2]^2$，$F_n(t)$ 是最小间距至少 $t$ 的最大无序距离和，$\delta=n^{-1/2}$，$\alpha=\sqrt3/2$，$t=t_n(L)=(1-L\delta)\delta/\sqrt\alpha$。对 $I=[a,b]$，$j_n(I)$ 是 $[t_n(b),t_n(a))$ 内的总真跳幅除以 $n^{3/2}$。对给定间距选取任意正则解析最优分支和任意非负平衡荷载。下文允许同分换支、无穷单侧斜率及任意大的角速度。

## 1. 结论与计量方法

在各轴上把接触荷载按[跨墙流](ContactFlow.md)分解为有向路径。记接触边 $e=ij$ 的单位向量为 $u=(x_j-x_i)/t$，方向角对 $\log t$ 的导数为 $\omega_e$，荷载为 $w_e$，$a_e=tw_e/n^2$。$c_{e,x},c_{e,y}$ 分别为该轴投影流中从一面墙直达对墙的路径所占比例，零流时取零。定义

$$
 b_e=(c_{e,x}-c_{e,y})u_xu_y,\qquad
 R_\beta=\sum_e 2a_e|b_e|(|\omega_e|-\beta)_+,\qquad
 \mathcal R_\beta(I)=\int_I\frac{R_\beta}{1-L\delta}\,dL .
$$

本篇的 $\mathcal R_\beta$ 按边计入超速部分，两轴的完整流比例相同时该边不计费。[快速转动积分](RotationBudget.md)的 $\mathcal R_n$ 计入指定间距上的全部下降。两者定义不同。积分时使用可测的荷载和路径分解。两者可分段半代数地选取，例如取范数最小的平衡解并依固定顺序逐路分流。由于每条边上任一轴的非完整路径流量不超过 $\sum_i |g_{i,k}|\le n^2$，有 $a_e|b_e|\le2t$，其中 $g_i=\nabla_i S$。故积分总是有限，见[外围转动](ExteriorRotation.md)第 4 节的有限变差论证。

**定理。** 对每个充分大的 $n$ 及任意长度为 17 的 $I\subset[10,2000]$，

$$
 \boxed{\quad j_n(I)+\mathcal R_1(I)>0.00552 .\quad} \tag{1}
$$

同样，$j_n([10,2000])+\mathcal R_1([10,2000])>17.904$。还可将速度阈值提高到 $1.03322$，此时在较长但固定的范围内有 $j_n([10,100010])+\mathcal R_{1.03322}([10,100010])>0.116$。第 5 节给出移除中央接触边的版本。本文为解析证明，未作 Lean 形式化。

## 2. 把单边估计中的损失写成平方

以下 $\beta\in\{1,1.03322\}$，参数 $L$ 属于任意固定的上述范围。设

$$
 p=-tF_n'(t)/n^2,\qquad
 q=\left(\sum_{i,k}(-g_{i,k})_+-F_n(t)\right)/n^2,\quad
 d_e=c_{e,x}u_x^2+c_{e,y}u_y^2.
$$

由[接触转角](ContactRotation.md)式 (2)，

$$
 \sum_e a_e=p,\qquad p-q\le A=\sum_e a_e d_e=\sum_e a_e b_e\omega_e .
$$

把每条边的质量 $a_e$ 分到四种取值 $\epsilon=(0,0),(1,0),(0,1),(1,1)$。比例 $\lambda_{e,\epsilon}$ 取均值为 $c_{e,x},c_{e,y}$ 的两个独立零一变量的联合分布。记 $d_\epsilon,b_\epsilon$ 为用 $\epsilon$ 代替 $c$ 后的值。两者关于 $c$ 都是线性的。令

$$
 D_\beta=\sum_{e,\epsilon}a_e\lambda_{e,\epsilon}D_{e,\epsilon},
 \qquad D_{e,\epsilon}=d_\epsilon+\beta^2(1-d_\epsilon)-2\beta|b_\epsilon|.
$$

按上述顺序，四个损失分别为
$\beta^2,(|u_x|-\beta|u_y|)^2,(|u_y|-\beta|u_x|)^2,1$。因为
$2A\le 2\beta\sum_e a_e|b_e|+R_\beta$ 且 $|b_e|\le\sum_\epsilon\lambda_{e,\epsilon}|b_\epsilon|$，得到

$$
 \boxed{\quad p\le(1+\beta^2)q-D_\beta+R_\beta.\quad} \tag{2}
$$

下一节证明大点数时 $D_\beta\ge k_\beta/p$，其中
$k_\beta=(0.0041)^2/(1+\beta^{-2})$。这个余量对速度没有要求。

## 3. 同时检验横向与竖向投影

令 $H$ 为奇的周期一三角波，在 $0\le x\le1/2$ 时取 $\min(x,1/2-x)$。置 $z=\beta(1/2-|y|)$，

$$
 \phi(x,y)=\frac{H(x+z)+H(x-z)}{2\beta},\qquad
 \psi(x,y)=\operatorname{sgn}(y)\frac{H(x+z)-H(x-z)}2 .
$$

$\phi$ 在左右墙为零，$\psi$ 在上下墙为零。在光滑处

$$
 (\phi_x,\phi_y,\psi_x,\psi_y)=(C/\beta,B,-B,-\beta C),
 \qquad |C|+|B|\le1,
$$

因为 $C,B$ 分别是两个斜率的半和及带符号的半差。

沿 $x$ 轴完整路径对 $\phi(x,y)$ 取终点值减起点值，沿 $y$ 轴非完整路径对 $\psi(x,y)$ 作同样操作。再交换两轴，分别使用 $\phi(y,x)$ 和 $\psi(y,x)$。各条路径乘其投影流量除以 $n^2$。完整路径的结果为零，非完整路径在站点处留下体力项。因此四项之和恰为

$$
 -\frac{1}{n^2}\sum_i\big(g_{i,y}\psi(x_i,y_i)+g_{i,x}\psi(y_i,x_i)\big)
 =-2J_\beta+O(\delta),\qquad J_\beta=\int_Q U_y(x,y)\psi(x,y)\,dx\,dy.
 \tag{3}
$$

这里 $(x_i,y_i)$ 表示第 $i$ 个点的两坐标。用到 $g_i/n=\nabla U(x_i,y_i)+O(\delta)$ 及胞元比较。即使 $\psi$ 在 $y=0$ 有跳跃，$U_y\psi$ 仍是 Lipschitz 函数，因为 $U_y$ 在此直线上为零。

将每条路径拆回边。每个增量取沿边的方向导数积分，另加可能的跳跃。在第一组中只有 $y$ 轴非完整路径遇到 $y=0$ 时需要计跳跃。每条路径至多两条边触及这条线。由 $g_{i,y}$ 在 $|y_i|>C_0t$ 时与 $y_i$ 同号，这些路径都在 $|y_i|\le C_0t$ 有站点源或汇。这条带中有 $O(nt)$ 个站点，各有 $|g_{i,y}|\le Cnt$，故跳跃项合计 $O(t^2)$。另一组同理。沿三角波折线的边可用任一侧的切向导数。沿 $y=0$ 时第一组的 $\psi$ 项因 $u_y=0$ 消失，$\phi$ 仍连续，交换两轴后同理。

沿边将方向导数对线段参数 $[0,1]$ 平均。在每个取值 $\epsilon$ 处，第一组被平均的表达式除去权 $a_e\lambda_{e,\epsilon}$ 后为

$$
 \epsilon_x u_x(\phi_x u_x+\phi_y u_y)
 +(1-\epsilon_y)u_y(\psi_x u_x+\psi_y u_y).
$$

这是因为轴向流量含投影绝对值，转为统一的边定向后变为带符号投影。再加上交换两轴的第二组。

- 若 $\epsilon=(1,0)$，第二组消失，第一组等于 $C(u_x^2/\beta-\beta u_y^2)$。其绝对值至多为 $\sqrt{1+\beta^{-2}}\sqrt{D_{e,\epsilon}}$，因为另一个因子 $|u_x|/\beta+|u_y|$ 至多为 $\sqrt{1+\beta^{-2}}$。$(0,1)$ 同理。
- 若 $\epsilon=(1,1)$，两组之和的绝对值至多为
  $\max(u_x^2,|u_xu_y|)+\max(u_y^2,|u_xu_y|)\le(1+\sqrt2)/2$。最后一步可设 $|u_x|\ge|u_y|$，再最大化 $u_x^2+|u_xu_y|$。若 $\epsilon=(0,0)$，上界多一个因子 $\beta$。由于 $(1+\sqrt2)/2<\sqrt{1+\beta^{-2}}$，两种情况也满足上项的统一估计。

因此由柯西不等式与 (3)，

$$
 2J_\beta\le\sqrt{(1+\beta^{-2})pD_\beta}+O(\delta). \tag{4}
$$

### 3.1 两个常数的严格下界

验证 $J_\beta>0.00205$。记 $G$ 为满足 $G'=H,G(0)=0$ 的偶周期函数，$0\le x\le1/4$ 时为 $x^2/2$，$1/4\le x\le1/2$ 时为 $1/16-(1/2-x)^2/2$。在第一象限内置

$$
 P(x,y)=(G(x+z)-G(x-z))/2,\qquad
 d_{\pm,\pm}=\sqrt{(1/2\pm x)^2+(1/2\pm y)^2}.
$$

有 $P_x=\psi$ 在内部成立，$P(0,y)=P(1/2,y)=0$。按 $x$ 分部积分，并对 $U$ 的积分分别取两次边界差得

$$
 J_\beta=4\int_{[0,1/2]^2} P\,A_0,\qquad
 A_0=-U_{xy}=d_{+,-}-d_{-,-}-d_{+,+}+d_{-,+}.
$$

$A_0$ 在两轴为零，对每个坐标均单调不减。事实上对 $x$ 求导，按 $1/2+x,1/2-x$ 分组，各组都是非负分子乘以较小距离的倒数减较大距离的倒数。对 $y$ 同理。边角由连续性得到。

将该象限等分为 $256^2$ 个边长 $h=1/512$ 的小方格。每格左下角与右上角的距离项用 $10^{-12}$ 为单位向下取整，四项带符号相加后分别减、加两个单位，得到 $A_-,A_+$，下界再与零取最大。记 $P_m$ 为格中心值。格内 $|P-P_m|\le h$，且 $P$ 的格平均与 $P_m$ 相差至多 $h^2$。前者用 $|H|\le1/4$，后者用 $\nabla P$ 的 Lipschitz 常数至多 $1+\beta^2$，一阶项平均为零。将乘积分为 $A_-P+(A_0-A_-)P$，得格平均下界

$$
 A_-(P_m-h^2)-(A_+-A_-)\big((-P_m)_++h\big).
$$

[整数核验](../../scripts/check_projection_gap.py)用整数平方根和有理运算验证这些下界的平均在两个参数处都大于 $0.00205$。格数与前面的因子 4 已相抵。由 (4) 得到 $D_\beta\ge k_\beta/p$，对充分大的 $n$ 一致成立。

## 4. 积分时保留平方损失

沿用[全局换点](SurfaceExchange.md)与[快速转动积分](RotationBudget.md)的常数 $p_0,q_0,G,G_3,H_3$，其中这里的 $G$ 是端点上界与下界的常数差。令 $T=b-a\ge17$。由三种半整数取整相位可选 $b'\in[b-H_3,b]$。写 $l=b'-a$，$P_n=p/(1-L\delta)$，则

$$
 p_0l-G_3-O(\delta)\le j_n([a,b'])+\int_a^{b'}P_n\,dL
 \le p_0 l+G+O(\delta).
$$

对任何固定 $L$ 上界，这些比较原样成立，误差常数可依赖该上界。由柯西不等式和跳幅非负性，

$$
 \int_a^{b'}\frac{dL}{p(1-L\delta)}
 \ge\int_a^{b'}\frac{dL}{P_n}
 \ge \frac{l^2}{p_0l+G+O(\delta)} .
$$

将 (2) 除以 $1-L\delta$ 后积分，使用 $q=q_0+O(\delta)$ 得

$$
 j_n(I)+\mathcal R_\beta(I)
 \ge [p_0-(1+\beta^2)q_0]l-G_3
       +\frac{k_\beta l^2}{p_0l+G}-O(\delta). \tag{5}
$$

分式随 $l$ 递增，故在其中取 $l=T-H_3$。线性项在 $\beta=1$ 时取同一长度，在 $\beta=1.03322$ 时取 $l=T$。代入 $T=17,1990,100000$ 的相应参数得到第 1 节的三个结论。对 $T=17,\beta=1$，右端主项大于 $0.00552259$。式 (5) 不要求逐段控制分支端点的速度。

## 5. 去掉中央边并计入换支

现在取 $\beta=1$，$I\subset[10,2000]$，$T=17$。按[中央窄带换支](SwitchLocalization.md)第 3、4 节取 $r=M\rho$，$\rho=n^{-1/4}$，固定 $M=40$，使用该文的 $\Phi,\widehat g,\widehat P,\lambda,Z,W,\mathscr W,e$。特别地，$\lambda=1+O(\rho)$，$Z'=P_n-\widehat P$。按[外围转动](ExteriorRotation.md)第 4 节，用 $\widehat g/\lambda$ 作体力选取非完整路径上的流。记各轴选取比例为 $h_{e,k}$，它们在中央方形内部的接触边上均为零。定义

$$
 \mathcal R_1^{\rm out}(I)=
 \int_I\frac{\sum_e 2a_e|h_{e,y}-h_{e,x}|\,|u_xu_y|(|\omega_e|-1)_+}{1-L\delta}\,dL.
$$

由于所选路径为非完整路径的一部分，这个积分也总有限。我们有

$$
 \boxed{\quad
 j_n(I)+\mathcal R_1^{\rm out}(I)+2\mathscr W(I)+C\sum_s e(X_s,Y_s)
 \ \ge\ 0.00552259-O(\rho).\quad} \tag{6}
$$

证明时将第 2、3 节中的 $c_{e,k}$ 改成 $1-h_{e,k}$。余下的流可能含非完整路径，但检验 (3) 时，余下流的体力为 $g-\widehat g/\lambda$，其绝对值总和除以 $n^2$ 为 $O(\rho)$。确实，在 $|x_{i,k}|\le r$ 时原体力为 $O(nr)$，在外部则用该文式 (8) 的证明，$\partial_k U$ 在另一坐标截平时至多改变 $Cr$，势误差为 $O(\delta)$，除以 $\lambda$ 另引入 $O(\rho)$。因此 $\phi$ 检验总和为 $O(\rho)$，$\psi$ 检验与原值相差 $O(\rho)$。所选路径不穿过相应中线。式 (4) 的误差变为 $O(\rho)$，常数的严格余量仍给出 $D_1\ge k_1/p$。

令 $R^{\rm out}$ 为 $\mathcal R_1^{\rm out}$ 被积式中的分子。由外围转动式 (9) 和此处 $D_1=p-2\sum_{e,\epsilon}a_e\lambda_{e,\epsilon}|b_\epsilon|$，

$$
 2(1-L\delta)\widehat P/\lambda
 \le 2q+p-D_1+R^{\rm out}.
$$

代入 $\widehat P=P_n-Z'$，移项并用 $\lambda\ge1$，得到

$$
 P_n-2q_0+\frac{k_1}{p(1-L\delta)}
 \le 2Z'+\frac{\lambda R^{\rm out}}{1-L\delta}+O(\rho)(1+P_n).
$$

按第 4 节在 $[a,b']$ 积分。由中央窄带换支式 (6)、(7) 及第 5 节，分段积分 $\int Z'$ 至多为 $\mathscr W(I)+C\sum_s e(X_s,Y_s)+O(\delta)$。再用 $\int_I P_n=O(1)$，除以 $\lambda$ 并利用各项非负性即得 (6)。

若无真跳跃，且能选到 $\mathcal R_1^{\rm out}(I)\le0.00552$、$\mathscr W(I)=o(1)$ 的分支，则因每个 $e$ 至多为 $M n^{-3/4}$，必须有 $\Omega(n^{3/4})$ 次同分切换。式 (1) 不需要估计换支，式 (6) 不需要计入中央边。两式都留下一个关于实际最优构型的上界问题。上述上界问题与真跳跃的存在性有别。[参数 39 的全局比较](InfiniteJumps.md)已证明无穷多个不同的 $n$ 满足 $J(n)>0$。$J(n)$ 是否无界仍是开放问题。

# 用站点速度给接触转角的平方和留出正余量

在[接触转角](ContactRotation.md)式 (3) 中，若压力超过 $q(X)$ 且达到转角平方和的下界，水平方向上未横跨全场的流必须集中在竖直方向上完整跨墙的边。这两类流分别对站点在竖直方向上的速度提出要求。下面用同一批站点比较这两项要求，给出不依赖点数的正余量。证明对速度没有预设上界，也不要求选出跨越多个正则开段的连续构型。

## 1. 结论与平方余项

设 $Q=[-1/2,1/2]^2$，$\alpha=\sqrt3/2$，$t$ 为最小间距参数，$F_n(t)$ 为最大无序点对距离和。固定常数 $C>0$。在

$$
|1-\alpha nt^2|\le C/\sqrt n
$$

的正则点，取任一活跃约束固定的解析最优分支 $X(t)$，取任一非负平衡荷载。沿用[接触转角](ContactRotation.md)第 2 节的记号，设

$$
g_i=\nabla_i S(X),\quad p=-tF_n'(t)/n^2,\quad
q=q(X)=\frac{\sum_{i,r}(-g_{i,r})_+-F_n(t)}{n^2},\quad k=p/q .
$$

这里 $r=x,y$，$q=q_0+O_C(n^{-1/2})$，$q_0=0.134286850133\ldots$。特别地，大点数时 $q>0$。

**定理。** 对所有充分大的 $n$，若 $p\ge 2q$，则

$$
\boxed{\quad
\frac{t^2 F_n''(t)}{n^2}\ \ge\ \sum_e a_e\omega_e^2
\ \ge\ p(k-1)+0.00016 .
\quad} \tag{1}
$$

余量不依赖 $p$ 的上界。本文给出解析证明，未做 Lean 形式化。它约束正则运动的曲率，尚未给出迫使真跳跃的区间。

写 $V_i=t x_i'(t)$。对有向接触边 $e=ij$ 记

$$
u=(x_j-x_i)/t,\qquad D=(V_j-V_i)/t=u+\omega_e u^\perp,\qquad a_e=tw_e/n^2 .
$$

其中 $w_e$ 是接触荷载，$\omega_e=d\theta_e/d\log t$，$u^\perp=(-u_y,u_x)$。在两轴上分别分解[跨墙流](ContactFlow.md)，$c_r=c_{e,r}$ 为第 $r$ 轴上完整跨墙的流量比例，投影流量为零时取零。完整跨墙流量两轴合计除以 $n^2$ 记为 $A$。由[接触转角](ContactRotation.md)式 (2) 和完整路径两端的法向速度为零，

$$
\sum_e a_e=p,\quad A=\sum_{e,r}a_ec_r u_r^2\ge p-q,\qquad
\sum_{e,r}a_ec_r u_rD_r=0 .
$$

定义四项非负余量

$$
R_r^c=\sum_e a_ec_rD_r^2,\qquad
R_r^i=\sum_e a_e(1-c_r)(D_r-ku_r)^2,\qquad
R=\sum_{r=x,y}(R_r^c+R_r^i).
$$

利用 $u\cdot D=1$ 和 $|D|^2=1+\omega_e^2$ 展开得

$$
R=\sum_e a_e\omega_e^2+p(k-1)^2-k^2A
\ \le\ \sum_e a_e\omega_e^2-p(k-1). \tag{2}
$$

下面证明 $R\ge0.00016$。

## 2. 竖直路径上的速度估计

以下对路径的流量一律除以 $n^2$。每条竖直方向的路径都沿 $y$ 严格递增，边上的流量是 $a_e|u_y|/t$。对完整路径 $P$，两端的 $V_y$ 为零，所以全路变差至少为 $2\max_{i\in P}|V_{i,y}|$。由 $\sum_{e\in P}t|u_y|=1$ 和柯西不等式，

$$
4\max_{i\in P}|V_{i,y}|^2\le
\left(\sum_{e\in P} t|D_y|\right)^2
\le\sum_{e\in P}\frac{t D_y^2}{|u_y|}.
$$

将路径最大值的平方按各边的投影长度分摊，逐路乘流量求和，得

$$
\sum_e a_ec_yu_y^2 \max_{i\in e}|V_{i,y}|^2\le R_y^c/4 . \tag{3}
$$

令 $B_y=\{i:1/8\le |x_{i,y}|\le5/16\}$。对这些站点设

$$
h_i=k\left(x_{i,y}-\tfrac12\operatorname{sgn} x_{i,y}\right).
$$

断言

$$
\sum_{i\in B_y}\frac{|g_{i,y}|}{n^2}|V_{i,y}-h_i|^2\le R_y^i. \tag{4}
$$

先验证符号。记 $U(x)=\int_Q|x-z|\,dz$。按[接触转角](ContactRotation.md)第 6.2 节的单元与圆环估计，

$$
g_i/n=\nabla U(x_i)+O_C(n^{-1/2}),
$$

且经验测度一致趋于方形均匀测度。先对积分的水平变量求原函数，再对观测点的横坐标求导，得到

$$
\partial_{xx}U(x,y)=\int_{-1/2}^{1/2}
\sum_{\pm}\frac{1/2\pm x}{\sqrt{(1/2\pm x)^2+(y-z)^2}}\,dz
\ \ge\ 1/\sqrt2 .
$$

零分母所在的单点可忽略。竖直方向同理。结合偶性可知，对于 $|x_{i,y}|\ge 1/8$，$g_{i,y}$ 与 $x_{i,y}$ 同号，且 $|g_{i,y}|\ge n/12$。

因此，$B_y$ 上半部站点的体力源发出的每条路径只能到达上墙，沿途没有站点汇。下半部的体力汇只能从下墙获得流量。这两族各占去一批不同的非完整源汇路，逐路求和时没有重复计数。沿各路径考察 $V_y-ky$，墙端 $V_y=0$，投影总长至多为一。故站点端的 $|V_{i,y}-h_i|^2$ 至多为 $\sum_{e\in P} t(D_y-ku_y)^2/|u_y|$。乘流量求和即得 (4)。

## 3. 横向非完整流对竖直速度的约束

取 $\eta=1/4$，$\phi_i=\min(\eta,|V_{i,y}|)$，$M_e=\max_{i\in e}\phi_i$。写

$$
T=\sum_e a_e(1-c_x) M_e^2,\qquad
Z=\sum_e a_e(1-c_x)u_x^2D_y^2.
$$

我们证明

$$
T\le R,\qquad Z\le4R . \tag{5}
$$

先把 $T$ 按 $c_y$ 和 $1-c_y$ 分为两项。对后一项，$|D-ku|\ge k-1$，故

$$
\sum_e a_e(1-c_x)(1-c_y)\le (R_x^i+R_y^i)/(k-1)^2 . \tag{6}
$$

于是这项至多为 $R/16$。对前一项，记 $d=1-1/k\ge1/2$。由

$$
1-ku_x^2=u_x(D_x-ku_x)+u_yD_y,\qquad
\sqrt d\le |u_y|+\frac{|1-ku_x^2|}{k\sqrt d},
$$

在权 $a_e(1-c_x)c_y$ 下对 $M_e$ 用二范数三角不等式，再用 $(1-ku_x^2)^2\le(D_x-ku_x)^2+D_y^2$、(3) 和 $M_e\le\eta$，得

$$
\left(\sum_e a_e(1-c_x)c_yM_e^2\right)^{1/2}
\le \frac{\sqrt{R_y^c}}{2\sqrt d}
    +\frac{\eta}{kd}\sqrt{R_x^i+R_y^c}
\le (1/\sqrt2+1/4)\sqrt R .
$$

因 $(1/\sqrt2+1/4)^2+1/16<1$，故 $T\le R$。

对于 $Z$，同样将权分为带 $c_y$ 和带 $1-c_y$ 的两份。在第一份中保留 $D_y$，第二份中分解为 $(D_y-ku_y)+ku_y$。对两份合成的二范数用三角不等式，由 $|u_xu_y|\le1/2$ 及 (6) 得

$$
\sqrt Z\le\sqrt{R_y^c+R_y^i}
+\frac{k}{2(k-1)}\sqrt{R_x^i+R_y^i}
\le 2\sqrt R .
$$

取 $\chi(x)=\operatorname{sgn}(x)\min(|x|,1/2-|x|)$。它的 Lipschitz 常数为一，绝对值至多 $1/4$，在左右两墙上为零。令 $\psi_i=\chi(x_{i,x})\phi_i^2$。横向流中去掉完整路径不会改变内点的流出减流入，左右墙处的改变量在乘 $\psi$ 后消失。因此将余下的流沿 $x$ 递增定向后（省去 $u_x=0$ 的边），

$$
\sum_i \frac{g_{i,x}}{n^2}\psi_i
=\sum_{e=ij}\frac{a_e(1-c_x)|u_x|}{t}(\psi_i-\psi_j).
$$

截断平方的差满足

$$
|\psi_i-\psi_j|\le t|u_x| M_e^2+\tfrac12 M_e t |D_y|.
$$

这是因为取绝对值和截断各自都是 $1$-Lipschitz 映射，且 $|\phi_i^2-\phi_j^2|\le 2 M_e|\phi_i-\phi_j|$。这里只比较端点值，速度穿过截断值时也成立。由 (5) 得

$$
\sum_i \frac{g_{i,x}}{n^2}\chi(x_{i,x})\phi_i^2
\le T+\tfrac12\sqrt{TZ}\le2R . \tag{7}
$$

## 4. 在同一批站点上合并

对 $i\in B_y$，$|h_i|\ge 3/8$。于是

$$
\phi_i^2\ge\eta^2-\tfrac45|V_{i,y}-h_i|^2 .
$$

当 $|V_{i,y}|\ge\eta$ 时显然成立。否则令 $v=|V_{i,y}|$，只需用
$v^2+\tfrac45(3/8-v)^2\ge 1/16$，这是完成平方的结果。

设 $b_i=g_{i,x}\chi(x_{i,x})/n^2$。由于 $\partial_x U$ 与 $\chi$ 同号，$\sum_i(-b_i)_+=o(1)$。又在 $B_y$ 内有 $|b_i|\le3|g_{i,y}|/n^2$。第 2 节的梯度估计、经验测度收敛和 $B_y$ 的边界零面积给出

$$
\sum_{i\in B_y}(b_i)_+
\ \ge\ \frac1{\sqrt2}\cdot\frac38\int_{-1/2}^{1/2}|x|\,|\chi(x)|\,dx-o(1)
=\frac{3}{256\sqrt2}-o(1).
$$

将 (4) 代入 (7)，得到

$$
2R+\tfrac{12}{5}R_y^i\ \ge\ \frac{3}{4096\sqrt2}-o(1).
$$

交换两轴再相加，利用 $R_x^i+R_y^i\le R$，得到

$$
R\ge\frac{15}{65536\sqrt2}-o(1)=0.00016184\ldots-o(1).
$$

全部误差只来自构型的静态逼近，与速度和荷载大小无关。结合 (2) 及[接触转角](ContactRotation.md)的二阶恒等式，得到 (1)。

## 5. 允许少量边转得更快

保持第 1 节的间距范围。现在取任一 $\beta\ge1$，令 $k=1+\beta^2$，**不再令 $k=p/q$**。将每条边的角速度截在 $[-\beta,\beta]$ 内，写

$$
\bar\omega_e=\max(-\beta,\min(\omega_e,\beta)),\quad
\tau_e=|\omega_e-\bar\omega_e|=(|\omega_e|-\beta)_+,\quad
\mathcal T_\beta=\sum_e a_e\tau_e,\qquad
\mathcal P_\beta=\sum_e 2a_e|u_xu_y|\tau_e .
$$

对充分大的 $n$，无须假定 $p\ge 2q$，有

$$
\boxed{\quad p\le kq-\frac{0.00016}{k}
           +\left(1+\frac{0.254}{k}\right)\mathcal T_\beta .\quad} \tag{8}
$$

还可把 (8) 右端的最后一项减为 $(1+15/(64k))\mathcal P_\beta+5\mathcal T_\beta/(256k)$。这里 $\mathcal P_\beta\le\mathcal T_\beta$，单边的 $2|u_xu_y|\tau_e$ 恰为 $|d(u_x^2)/d\log t|$ 超过 $2\beta|u_xu_y|$ 的正部。证明中 $V_i$ 始终是真实站点速度，截断后的边增量无需来自某组站点速度。

### 5.1 截断后的平方余项

令 $\bar D=u+\bar\omega_e u^\perp$，把第 1 节四个余项中的 $D$ 换为 $\bar D$，记为 $\bar R_r^c,\bar R_r^i$，总和为 $\bar R$。由 $u\cdot\bar D=1$，展开得

$$
\bar R=\sum_e a_e\bar\omega_e^2+p(k-1)^2-k^2 A
   +2k\sum_{e,r}a_ec_r u_r(\bar D_r-D_r).
$$

同一边的最后两轴系数合起来是
$(c_y-c_x)u_xu_y(\bar\omega_e-\omega_e)$，绝对值至多 $|u_xu_y|\tau_e$。应用 $A\ge p-q$ 及 $\beta^2=k-1$，得

$$
\bar R\le k^2q-kp+k\mathcal P_\beta . \tag{9}
$$

### 5.2 两类竖向路径的误差

记

$$
B_r^c=\sum_e a_ec_r |u_xu_y|\tau_e,\qquad
B_r^i=\sum_e a_e(1-c_r)|u_xu_y|\tau_e,\qquad
C_r=\sum_e a_e(1-c_r)u_r^2\tau_e .
$$

这里上标仍区分完整路和其他路。保留第 3 节的 $\eta=1/4$、$\phi_i$ 和 $M_e$。对一条沿 $y$ 递增的完整路 $P$ 令

$$
E_P=\sum_{e\in P}\frac{t\bar D_y^2}{|u_y|},\qquad
B_P=\sum_{e\in P}t|u_x|\tau_e .
$$

因为 $|D_y-\bar D_y|=|u_x|\tau_e$，由第 2 节的变差估计，$m_P=\max_{i\in P}\phi_i$ 满足 $2m_P\le\sqrt{E_P}+B_P$。于是

$$
m_P^2\le E_P/4+\eta B_P .
$$

事实上当 $m_P>\sqrt{E_P}/2$ 时，两数之差至多 $B_P/2$，和至多 $2\eta$。其余情形直接成立。按 (3) 的方式分摊并求和，得到

$$
\sum_e a_ec_y u_y^2 M_e^2\le \bar R_y^c/4+\eta B_y^c . \tag{10}
$$

对于 (4) 使用的其他路径，把 $E_P$ 中的 $\bar D_y$ 换成 $\bar D_y-ku_y$，$B_P$ 不变。沿路径求和，真实的 $V_{i,y}-h_i$ 等于一个绝对值至多 $\sqrt{E_P}$ 的数加上绝对值至多 $B_P$ 的误差。函数 $z\mapsto\min(\eta,|z|)^2$ 的 Lipschitz 常数为 $2\eta$，故第 4 节的完成平方不等式给出

$$
\phi_i^2\ge\eta^2-\tfrac45 E_P-2\eta B_P .
$$

将这个不等式逐路乘以流量求和。每个站点 $i$ 对应的体力源或汇的总流量为 $|g_{i,y}|/n^2$，故

$$
\sum_{i\in B_y}\frac{|g_{i,y}|}{n^2}(\eta^2-\phi_i^2)
\le \tfrac45\bar R_y^i+\tfrac12 B_y^i . \tag{11}
$$

### 5.3 横向分部求和

保持 $T$ 不变，令 $\bar Z$ 为 $Z$ 中 $D_y$ 换为 $\bar D_y$ 后的值。因为 $\bar D\cdot u=1$，第 3 节式 (6) 及 $\bar Z\le4\bar R$ 原样成立，均使用带横线的余项。对 $T$ 中带 $c_y$ 的部分使用 (10)，得

$$
T\le
\left(\frac{\sqrt{\bar R_y^c+B_y^c}}{2\sqrt d}
+\frac{\eta}{kd}\sqrt{\bar R_x^i+\bar R_y^c}\right)^2
+\frac{\bar R}{16}
\le\bar R+B_y^c .
$$

在 $\psi_i-\psi_j$ 的估计中用 $|D_y|\le|\bar D_y|+|u_x|\tau_e$。乘以横向非完整流量 $a_e(1-c_x)|u_x|/t$ 后，由 $M_e\le1/4$，误差总和至多 $C_x/8$。因此

$$
\sum_i b_i\phi_i^2
\le T+\tfrac12\sqrt{T\bar Z}+\tfrac18 C_x
\le 2\bar R+\tfrac32 B_y^c+\tfrac18 C_x .
$$

这里最后一步用了 $\sqrt{T\bar R}\le(T+\bar R)/2$。由 (11) 及 $B_y$ 内 $|b_i|\le3|g_{i,y}|/n^2$，得到

$$
2\bar R+\tfrac{12}5\bar R_y^i+
\tfrac32(B_y^c+B_y^i)+\tfrac18 C_x
\ge\frac{3}{4096\sqrt2}-o(1).
$$

交换两轴相加。由 $\sum_r(B_r^c+B_r^i)=\mathcal P_\beta$ 和 $C_x+C_y\le\mathcal T_\beta$，故

$$
\tfrac{32}5\bar R+\tfrac32\mathcal P_\beta+\tfrac18\mathcal T_\beta
\ge\frac6{4096\sqrt2}-o(1).
$$

于是 $\bar R+(15/64)\mathcal P_\beta+(5/256)\mathcal T_\beta\ge0.00016$。代入 (9)，再用 $65/256<0.254$ 即得 (8) 及其加强式。与第 4 节相同，误差只来自静态估计。

## 6. 在最大间距附近积分

取 $\delta=n^{-1/2}$，$t=t_n(L)=(1-L\delta)\delta/\sqrt\alpha$，$I=[10,2000]$。沿正则开段任选有限分段解析最优分支，荷载可分段半代数地选取。记 $j_n(I)$ 为 $[t_n(2000),t_n(10))$ 上的总真跳幅除以 $n^{3/2}$。为使反常积分总是有限，令

$$
\mathcal B_\beta(I)=\int_I
\min\left(\mathcal T_\beta,\frac{p}{1+0.254/k}\right)
\frac{dL}{1-L\delta}.
$$

所取最小值至多为 $p$，其积分由总下降控制。因为 $kq-0.00016/k>0$，式 (8) 右边的 $\mathcal T_\beta$ 也可以替换成这个最小值。

记 $\Delta=p_0-kq_0+0.00016/k$。若 $\Delta>0$，则

$$
\boxed{\quad
j_n(I)+(1+0.254/k)\mathcal B_\beta(I)
\ \ge\ \Delta(1990-H_3)-G_3-o(1).
\quad} \tag{12}
$$

事实上，[快速转动积分](RotationBudget.md)第 2 节选取 $b'\in[2000-H_3,2000]$，使 $[10,b']$ 上的总下降除以 $n^{3/2}$ 至少为 $p_0(b'-10)-G_3-o(1)$。另一方面，该总下降等于相应的归一化跳幅加 $\int_{10}^{b'}p\,dL/(1-L\delta)$。对后者应用上面截断后的 (8)，并用 $q=q_0+O(\delta)$，再由跳幅和截断积分的非负性扩大到 $I$，即得 (12)。

取 $\beta=1.03315$，大于[接触转角](ContactRotation.md)第 3 节的 $\beta_*=1.03311634\ldots$。此时 $k=2.0673989225$。由两篇札记的常数界 $p_0>0.27761514$、$q_0<0.13428686$、$H_3<1.612$、$G_3<0.134053$，直接代入得

$$
\Delta>0.0000680222,\qquad
\Delta(1990-H_3)-G_3>0.001201 .
$$

所以对每个充分大的 $n$，若上述窗口中没有真跳跃，则 $\mathcal B_{1.03315}(I)>0.001$。另取 $\beta=1$，同样计算得到 $\Delta(1990-H_3)-G_3>18.0028$，无真跳跃时 $\mathcal B_1(I)>15.97$。两条结论都允许同分换支。它们约束角速度超出阈值的加权总量。是否有无穷多个点数违反这种要求仍待证明。

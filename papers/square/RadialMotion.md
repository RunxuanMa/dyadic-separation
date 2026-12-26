# 中央空盘扩张时的均方根位移、接触转角和曲率

取单位正方形 $Q=[-1/2,1/2]^2$。记 $F_n(t)$ 为最小间距至少 $t$ 时的最大无序距离和，采用[中央空盘](CentralChains.md)的参数

$$
\alpha=\sqrt3/2,\qquad \delta=n^{-1/2},\qquad \rho=n^{-1/4},
\qquad t=t_n(L)=\delta(1-L\delta)/\sqrt\alpha .
$$

令 $I=[a,b]\subset[10,2000]$，$b-a=17$。在 $L$ 增大时，间距减小，中央空盘扩张。这里证明，端点之间最小均方根位移的阶恰为 $\delta\sqrt{\log n}$。即使运动途中反复改变接触或出现真跳跃，这个端点结论仍成立。证明用到从空盘外缘一直到固定半径的各层计数。

## 1. 端点位移的精确量级

定义

$$
D_2(X,Y)=\min_{g,\pi}
\left(\frac1n\sum_i|x_i-g y_{\pi(i)}|^2\right)^{1/2},
$$

其中 $g$ 取正方形的八个对称，$\pi$ 取标号置换。令

$$
\Gamma=34-16/\sqrt\alpha-2\sqrt\alpha=14.94567137\ldots,\qquad
c_2=\frac{\Gamma}{2\sqrt{2\pi}}=2.98123010\ldots .
$$

对任意端点最优者，包括各自独立选择的闭约束最优者或右迹最优者，有

$$
\boxed{\quad
(c_2-o(1))\delta\sqrt{\log n}
\le D_2(X_a,X_b)\le C\delta\sqrt{\log n}.
\quad} \tag{1}
$$

这里右迹最优者指在严格可行集的闭包上达到最大值的构型。上界甚至允许两端均为任意可行构型。下界常数来自空盘估计，未证明最优。全文的误差对上述参数和构型一致。

### 1.1 每一层都有点数差

以下记 $\langle f_i\rangle=n^{-1}\sum_i f_i$。对一个构型，令 $N(r)$ 计到中心欧氏距离至多为 $r$ 的点，$m=\min_i |x_i|$。按[全局换点](SurfaceExchange.md)第 2、3 节取半径 $Rt$ 内的子胞元，$R=1/\sqrt3$，每个面积 $A=\alpha t^2$，并集记为 $V$。记 $\nu_t(Q)=|Q\setminus V|/t$。由[中央空盘](CentralChains.md)第 1 节，

$$
\begin{aligned}
0.9\rho<m<36\rho,\qquad
\pi m^2/\delta&\ge 2L-16/\sqrt\alpha-o(1),\\
\nu_t(Q)&\le 2\sqrt\alpha L+2\alpha+O(\delta).
\end{aligned}
$$

令 $40\rho\le r\le1/10$。在 $a$ 端，半径 $r-Rt_a$ 的盘里除空缺外只能由所计站点的胞元覆盖。在 $b$ 端，所计站点的胞元都在半径 $r+Rt_b$ 的盘内，且避开半径 $m_b-Rt_b$ 的开盘。因此

$$
N_a(r)\ge\frac{\pi(r-Rt_a)^2-t_a\nu_{t_a}(Q)}{A_a},\qquad
N_b(r)\le\frac{\pi(r+Rt_b)^2-\pi(m_b-Rt_b)^2}{A_b}.
$$

利用 $1/A=n+2L\sqrt n+O(1)$，得到

$$
\frac{N_a(r)-N_b(r)}{\sqrt n}
\ge \Gamma-34\pi r^2-\frac{4\pi R}{\sqrt\alpha}r-o(1).
\tag{2}
$$

### 1.2 对数积分

令 $\psi_n(r)$ 为把 $\log r$ 在 $40\rho$ 以下及 $1/10$ 以上分别延伸为常数的函数，记 $r_i=|x_i|$。将 (2) 对 $dr/r$ 积分，右边的 $r$ 和 $r^2$ 项只给出有界误差，故

$$
\frac1{\sqrt n}\sum_i[\psi_n(r_i(b))-\psi_n(r_i(a))]
\ge (\Gamma/4-o(1))\log n . \tag{3}
$$

对任一单端最优者有

$$
\langle r_i^{-1}\rangle=O(1),\qquad
\langle r_i^{-2}\rangle\le(\pi/2+o(1))\log n. \tag{4}
$$

事实上 $N(r)/n\le\pi(r+Rt)^2/(nA)$，且 $r_i>0.9\rho$。把计数函数乘 $2/r^3$ 从 $0.9\rho$ 积到 1 并加上 1，得到第二式，乘 $1/r^2$ 同理得第一式。两式对任意分支的单侧极限也成立。

对任意匹配及正方形对称有
$\psi_n(|y_i|)-\psi_n(|x_i|)\le |y_i-x_i|/|x_i|$。
半径减小时左边非正，增加时只需对数的切线界。结合 (3)、(4) 及柯西不等式即得 (1) 的下界。

## 2. 任意两套可行点都能以同阶位移配对

取任一可行构型，把质量 $1/n$ 均摊到各自子胞元，再将越出方形的部分沿相应墙镜面反射回来，角部按两个坐标各反射一次。搬运距离为 $O(t)$。所得概率密度 $f$ 一致有界，因为反射至多四重覆盖，且 $1/(nA)=1+O(t)$。由越界和空缺面积均为 $O(t)$，有
$\|f-1\|_1=O(t)$，故 $\|f-1\|_2^2=O(t)$。

把方形平移至 $[0,1]^2$，在标准正交归一余弦基下展开 $f-1$，记系数为 $b_k$，$k\in\mathbb N_0^2\setminus\{0\}$。各基函数绝对值至多 2，故 $|b_k|\le Ct$。对零均值解 $-\Delta u=f-1$ 取齐次 Neumann 边界条件，则

$$
\int_Q|\nabla u|^2=\sum_{k\ne0}\frac{|b_k|^2}{\pi^2|k|^2}
\le C t^2\log(1/t).
$$

这里 $|k|\le t^{-1/2}$ 的部分按圆环计数求和，高频部分由 Parseval 等式至多为 $Ct\|f-1\|_2^2$。

为说明这个能量确实给出运输，先将 $f$ 偶反射再周期延拓，在周期方形上用光滑非负偶核逼近，核关于各轴对称。所得光滑密度保持非负、总质量与上述范数界。先对这种光滑密度，令

$$
f_s=(1-s)^2+(1-(1-s)^2)f,\qquad
v_s=\frac{2(1-s)\nabla u}{f_s}\qquad(0\le s<1).
$$

有 $\partial_s f_s+\operatorname{div}(f_s v_s)=0$，速度切于墙。到任意 $s<1$ 为止，光滑常微分方程的流把均匀密度送到 $f_s$，这也可沿流对密度乘雅可比行列式求导验证。沿各轨迹用柯西不等式，平均平方位移至多为

$$
\int_0^s\int_Q f_\tau |v_\tau|^2\,dx\,d\tau
\le4\int_Q|\nabla u|^2 .
$$

令 $s\uparrow1$ 再令平滑尺度趋于零，在紧集 $Q^2$ 上取耦合的弱极限，界保持成立。于是每套经验分布到均匀分布的均方根运输代价至多 $Ct\sqrt{\log(1/t)}$。将两套运输沿共同的均匀分布拼接，利用均方根的三角不等式得到同阶代价。最终两组等质量原子间的耦合矩阵乘 $n$ 后为双随机矩阵，可分解为置换矩阵的凸组合，至少一项的平方代价不超过平均值。这就证明了 (1) 的上界。

## 3. 同分切换和向墙的单调接触路

在 $I$ 上任选有限分段解析的闭约束最优分支，每段活跃约束固定。记 $\mathcal S_2$ 为内部各处左右极限之间 $D_2$ 的总和，两个端点也计入所选端点最优者和相邻极限之间的距离。它包括同分换支以及真跳跃造成的构型变动，按对称与重编号相同的两套点不产生代价。若整个区间无真跳跃且端点按相邻极限选取，则只需计同分切换。

令 $W_i=-t\,dx_i/dt$，于是 $dx_i/dL=\delta W_i/(1-L\delta)$。沿各段积分并使用三角不等式得到

$$
\frac{\mathcal S_2}{\delta}+
\int_I \frac{\langle |W_i|^2\rangle^{1/2}}{1-L\delta}\,dL
\ge(c_2-o(1))\sqrt{\log n}. \tag{5}
$$

下文还可把 $W_i$ 换成 $W_i-\langle W_i\rangle$。事实上每个可行构型的重心距原点为 $O(t)$，由第 2 节对坐标函数比较即得。两端移去各自重心后 (1) 的下界只损失 $O(t)$，切换时减去重心不会增加均方根代价。这证明了去重心版本。

### 3.1 只沿最近墙方向前进

现改用方形半径 $s_i=\|x_i\|_\infty$。对于每一点，选一面最近的墙，写其外法向为 $\nu_i$，于是 $s_i=\nu_i\cdot x_i$。出现并列时可任取一面，在分支上作有限细分即可求导。由 $s_i\ge m/\sqrt2\gg t$ 及[外围转动](ExteriorRotation.md)式 (2) 和其后的梯度符号估计，$g_i\cdot\nu_i>0$，其中 $g_i$ 为距离和对该点的梯度。若未贴墙，必有一条接触沿 $\nu_i$ 投影严格增加，否则沿此方向单独移动会提高得分。沿路该坐标投影继续增加，梯度符号保持，故可一直走到指定墙。后续点不必以此墙为最近墙。

沿任一路径 $P_i$ 按前进方向记接触向量为 $tu_e$，$u_e^\perp$ 为逆时针旋转直角后的向量，$\omega_e=d\theta_e/d\log t$ 为接触方向角速度。沿用[贴墙路的恒等式](WallChains.md)，令

$$
T_i=\sum_{e\in P_i}t(\nu_i\cdot u_e^\perp)\omega_e,\qquad
\frac{ds_i}{dL}=\frac{\delta}{1-L\delta}(1/2-s_i+T_i).
$$

第二式直接由 $1/2-s_i=\sum_{P_i} t\,\nu_i\cdot u_e$ 求导，所以 $T_i$ 与选路无关。已贴墙的点用空路。

采用同一个截断函数 $\psi_n$，将第 1 节的两个圆形计数区域换成边长 $2s$ 的同心方形。对 $40\rho\le s\le1/10$，所扣除的中央空盘仍完整落在计数方形内。用 $4(s\pm Rt)^2$ 代替 $\pi(r\pm Rt)^2$，得点数差除以 $\sqrt n$ 后至少为
$\Gamma-136s^2-16Rs/\sqrt\alpha-o(1)$。于是 (3) 对 $s_i$ 原样成立，(4) 中的 $\pi/2$ 改为 $2$。在每个切换处，对数和的正增量除以 $\sqrt n$ 后至多为
$(\sqrt2+o(1))\sqrt{\log n}\,D_2/\delta$，因为方形半径也满足 Lipschitz 常数一及对称不变性。分支内部用 $ds_i/dL$ 的公式和柯西不等式，基准项由 $\langle s_i^{-1}\rangle=O(1)$ 只贡献 $O(1)$。合并即得

$$
\boxed{\quad
\frac{\mathcal S_2}{\delta}+
\int_I\frac{\langle (T_i)_+^2\rangle^{1/2}}{1-L\delta}\,dL
\ge\left(\frac{\Gamma}{4\sqrt2}-o(1)\right)\sqrt{\log n}.
\quad} \tag{6}
$$

系数 $\Gamma/(4\sqrt2)=2.64204639\ldots$。这不要求原来空盘边缘的标号相互连通。由路径投影总长至多 $1/2$，还有

$$
(T_i)_+\le \tfrac12\max_{e\in P_i}
\left(\frac{(\nu_i\cdot u_e^\perp)\omega_e}{\nu_i\cdot u_e}\right)_+ ,
$$

空路右侧取零。因此若 $\mathcal S_2=o(\delta\sqrt{\log n})$，必有某一正则位置及一点，使其每条上述路径都有一条边的括号量至少为 $0.30\sqrt{\log n}$，因为 $2\Gamma/(4\sqrt2\cdot17)>0.30$。若每点能选择投影 $\nu_i\cdot u_e\ge\sigma>0$ 的路径，便有某条实际接触边满足 $|\omega_e|\ge0.30\sigma\sqrt{\log n}$。没有投影下界时，路径接近墙的切向也可以增大比值。

## 4. 压力与曲率

在正则分支上写

$$
p=-tF_n'(t)/n^2,\qquad K=t^2 F_n''(t)/n^2,\qquad
P_n(L)=p/(1-L\delta).
$$

以下给出与接触路方向无关的估计

$$
\boxed{\quad
\frac{\mathcal S_2}{\delta}
+\big(\sqrt{24\sqrt2}+o(1)\big)
\int_I\frac{\sqrt K}{1-L\delta}\,dL
\ge(c_2-o(1))\sqrt{\log n}.
\quad} \tag{7}
$$

### 4.1 距离和的二阶型

记 $X_i=x_i-\langle x_i\rangle$，$W_i^0=W_i-\langle W_i\rangle$。去掉最佳均匀伸缩项，令

$$
\lambda=\frac{\langle X_i\cdot W_i^0\rangle}{\langle |X_i|^2\rangle},
\qquad Z_i=W_i^0-\lambda X_i,\qquad B_i=Z_i^\perp .
$$

由[转角与曲率公式](ContactRotation.md)第 2 节，接触荷载的转角平方项非负。距离和的 Hessian 对平移和均匀伸缩为零。故由直径上界 $\sqrt2$，

$$
K\ge\frac1{n^2}\sum_{i<j}
\frac{[(X_i-X_j)\cdot(B_i-B_j)]^2}{|x_i-x_j|^3}
\ge \frac1{2\sqrt2}\frac1{n^2}\sum_{i<j}
[(X_i-X_j)\cdot(B_i-B_j)]^2.
$$

令 $C_X=\langle X_i X_i^\top\rangle$，$C_B=\langle B_i B_i^\top\rangle$，$M=\langle X_i B_i^\top\rangle$。将最后的点对平均按两个独立均匀标号展开，用两组均值都为零，得

$$
\begin{aligned}
\frac1{n^2}\sum_{i<j}[(X_i-X_j)\cdot(B_i-B_j)]^2
&=\langle(X_i\cdot B_i)^2\rangle+\langle X_i\cdot B_i\rangle^2\\
&\quad+\operatorname{tr}(C_X C_B)+\operatorname{tr}(M^2).
\end{aligned}
$$

由 $M_{12}-M_{21}=\langle X_i\cdot Z_i\rangle=0$，矩阵 $M$ 对称，故最后一项非负。经验分布对二次多项式的平均与均匀积分相差 $O(t)$，所以 $C_X=I_2/12+O(t)$。这就给出

$$
\langle |Z_i|^2\rangle^{1/2}\le
(\sqrt{24\sqrt2}+o(1))\sqrt K . \tag{8}
$$

### 4.2 伸缩项由压力控制

由 $\sum_i g_i=0$、$\sum_i g_i\cdot x_i=F_n(t)$ 及 $|g_i|\le n$，

$$
p=\frac{1}{n^2}\sum_i g_i\cdot W_i
=\lambda\, F_n(t)/n^2+\frac{1}{n^2}\sum_i g_i\cdot Z_i.
$$

因 $F_n(t)/n^2$ 一致趋于正数，(8) 给出 $|\lambda|\le C(p+\sqrt K)$。由[快速转动积分](RotationBudget.md)式 (1)、(2)，即使出现真跳跃也有 $\int_I P_n(L)\,dL=O(1)$。

为保持 (7) 的系数，直接对去重心后的半径 $r_i^0=|X_i|$ 用对数积分。因重心为 $O(t)$，$r_i^0/r_i=1+O(t/\rho)$，(4) 仍成立。用 $\langle r_i^{-1}\rangle=O(1)$，每个端点的截断对数和除以 $\sqrt n$ 后因移去重心只改变 $O(\sqrt n\,t)=O(1)$，故 (3) 也成立。每处切换仍可用原 $D_2$ 控制，因为去重心不会增加平方代价。

在各正则段内部几乎处处有

$$
\frac{d}{dL}\frac1{\sqrt n}\sum_i\psi_n(r_i^0)
\le\frac{1}{1-L\delta}
\left(|\lambda|+\langle |Z_i|^2\rangle^{1/2}
                        \langle(r_i^0)^{-2}\rangle^{1/2}\right).
$$

合并各段和切换，再除以 $\sqrt{(\pi/2)\log n}$。伸缩项的积分除后至多为
$O(1/\sqrt{\log n})(1+\int_I\sqrt K/(1-L\delta)\,dL)$。由 (8) 即得 (7)。各分支坐标有界且半代数，故逐段积分可从内部趋于端点。非负曲率积分若无穷大，不等式自动成立。

特别地，若 $\mathcal S_2=o(\delta\sqrt{\log n})$，那么

$$
\int_I\sqrt K\,dL\ \ge\
\left(\frac{c_2}{\sqrt{24\sqrt2}}-o(1)\right)\sqrt{\log n}
=(0.51171998\ldots-o(1))\sqrt{\log n}.
$$

由柯西不等式及各开段内 $P_n'(L)=\delta K/(1-L\delta)^2$，还得到

$$
\int_{I\ {\text{正则}}} P_n'(L)\,dL
\ge\left(\frac{c_2^2}{17\cdot24\sqrt2}-o(1)\right)\delta\log n.
$$

这里累加的是各光滑段内的压力增量。跨越连续下折时压力可以下降，所以上式不直接估计两端压力差。

## 5. 对真跳跃问题的含义

若在某列点数的长度 17 窗口上，反设无真跳跃后总能选到同分切换代价为 $o(\delta\sqrt{\log n})$ 的分支，且 $\int_I\sqrt K\,dL\le0.51\sqrt{\log n}$，则由 (7) 得到矛盾。也可以改用 (6) 的单调接触路检验。对于任一切换，(1) 的上界只保证其均方根代价为 $O(\delta\sqrt{\log n})$，与整个窗口所需的量级相同。要用本节运动判据找到更多跳跃，仍需控制实际同分切换和光滑运动的总贡献。[参数 39 的全局比较](InfiniteJumps.md)已证明无穷多个不同的 $n$ 满足 $J(n)>0$。$J(n)$ 是否无界仍是开放问题。本文为解析证明，未作 Lean 形式化。

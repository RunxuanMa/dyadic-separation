# 真实堆积端点之间的跳幅和压力

下面是解析证明。对每个点数只看紧挨最大间距的一段，不假设这段内只有一条最优分支。段内可以出现跳跃、竖直连续下折、其他换支，最大间距本身也可以在多个点数上重复。

## 1. 端点窗口及主要结论

令 $Q=[-1/2,1/2]^2$，$T_n$ 为 $n$ 点在 $Q$ 的最大可行间距，$F_n(t)$ 为间距至少 $t$ 时的最大无序点对距离和。记

$$
A_n=F_n(T_n),\qquad I_n=[T_{n+1},T_n),\qquad
V_n=F_n(T_{n+1})-A_n,\qquad
\ell_n=\log(T_n/T_{n+1}).
$$

若 $T_{n+1}=T_n$，区间为空且 $V_n=\ell_n=0$。设

$$
U(x)=\int_Q |x-y|\,dy,\quad c_0=\log(1+\sqrt2),\quad
U_0=U(0)=\frac{\sqrt2+c_0}{6},\quad
D_0=\int_Q U=\frac{2+\sqrt2+5c_0}{15}.
$$

常数取自[正方形跳跃札记](SquareJumps-zh.pdf)第 6 页。令

$$
p_0=2(D_0-U_0)=0.27761514986\ldots,\qquad \alpha=\sqrt3/2.
$$

在 $F_n$ 的开解析分段上定义无量纲压力 $p_n(t)=-tF_n'(t)/n^2$。积分只在这些开段上取值。记半开区间内所有向右跳降的总幅度为

$$
D_n^{\rm jump}=\sum_{s\in I_n}\bigl(F_n(s)-F_n(s+)\bigr).
$$

**定理。** 任取 $0<\delta<p_0$，设 $10^4\le N<M\le 2N$ 为整数，$L=M-N$。则

$$
\boxed{\quad\sum_{n=N}^{M-1}\bigl[V_n-(p_0-\delta)n^2\ell_n\bigr]
\ \ge\ \frac{\delta}{4}(M^2-N^2)-36N^{3/2}.\quad} \tag{1}
$$

如果 $L\ge 144\sqrt N/\delta$，则至少有 $\delta L/(232\sqrt N)$ 个不同的 $n\in[N,M)$ 同时满足 $T_{n+1}<T_n$ 及

$$
V_n-(p_0-\delta)n^2\ell_n\ge \delta N/8. \tag{2}
$$

这些 $n$ 各自满足以下至少一项。

1. $D_n^{\rm jump}\ge \delta N/16$。
2. $\displaystyle n^2\int_{I_n} (p_n(t)-p_0+\delta)_+\,\frac{dt}{t}\ge \delta N/16$。特别地，有正则开段内的参数 $t$ 满足 $p_n(t)>p_0-\delta$。

第二项中的正则开段指有限解析分割内可选取解析全局最优构型、活跃约束不变且 $F_n$ 可微的开段。这里不要求所有活跃行线性无关。

取 $M=2N$，当 $N\ge(144/\delta)^2$ 时，满足 (2) 的点数至少为 $\delta\sqrt N/232$。取 $L=\lceil 144\sqrt N/\delta\rceil$，对每个充分大的 $N$，至少有一个点数满足 (2)。因此若所有充分大的点数均无真跳跃，高压力的第二项必须在每个这样的短块中出现。反过来，若对某固定 $\delta$ 和无穷多个这类短块，所有正则点均有 $p_n(t)\le p_0-\delta$，则有无穷多个发生真跳跃的点数。这个推论不假设端点 $T_{n+1}$ 本身一定是 $n$ 点的真跳跃位置。

## 2. 两个相邻堆积端点间的统一估计

对 $n\ge10^4$ 和 $T_{n+1}\le t\le T_n$，任意 $t$ 分离的 $n$ 点构型 $X$ 都满足

$$
\left|\frac1n\sum_i f(x_i)-\int_Q f\right|\le\frac{5}{\sqrt n}
\quad\text{对每个 }1\text{-Lipschitz 函数 }f. \tag{3}
$$

事实上，三角格作平移平均，给出 $T_j\ge 1/\sqrt{\alpha j}$。截断 Voronoi 单元给出 $\alpha j T_j^2\le (1+2T_j/\sqrt3)^2$。具体地，每个站点可在距它至多 $t/\sqrt3$ 的平面 Voronoi 区域中分得面积 $\alpha t^2$，见札记第 5 页的弓形估计。故

$$
\frac1{\sqrt{\alpha(n+1)}}\le t\le
\frac1{\sqrt{\alpha n}-2/\sqrt3}\le\frac{1.1}{\sqrt n}.
$$

令这些单元的并为 $S$，$a=|S|=\alpha nt^2\ge n/(n+1)$。由 $t/\sqrt3\le 0.64/\sqrt n$，

$$
|S\setminus Q|\le(1+1.28/\sqrt n)^2-1\le 2.58/\sqrt n,\qquad
|Q\setminus S|\le 2.59/\sqrt n.
$$

将每点的质量 $1/n$ 均摊到相应单元，再把密度 $\mathbf1_S/a$ 与 $\mathbf1_Q$ 比较。两者扣去重叠部分后各自剩下的质量为 $\max\{|S\setminus Q|/a,|Q\setminus S|\}\le 2.6/\sqrt n$。集合 $S\cup Q$ 的直径小于 $1.5$。第一次摊开的位移至多 $0.64/\sqrt n$，第二次任意搬运剩余质量，总代价至多 $(0.64+1.5\times 2.6)/\sqrt n$。若 $f$ 只在 $Q$ 上定义，可用 $x\mapsto\inf_{y\in Q}(f(y)+|x-y|)$ 作延拓。由此得 (3)。

对两端变量各用一次 (3)，无序距离和满足

$$
\left|F_n(t)-\tfrac12 D_0n^2\right|\le5n^{3/2},\qquad
0\le V_n\le10 n^{3/2}. \tag{4}
$$

同时，距中心最近的站点 $x_i$ 满足 $|x_i|\le n^{-1/4}$。否则以中心为圆心、半径 $n^{-1/4}-0.64n^{-1/2}$ 的开圆盘在 $Q$ 内，和 $S$ 不交，其面积至少为 $\pi(1-0.064)^2/\sqrt n>2.59/\sqrt n$，矛盾。对 $y\ne0$，平方根切线给出

$$
|x-y|\le |y|-\frac{x\cdot y}{|y|}+\frac{|x|^2}{2|y|}.
$$

利用中心对称性及 $\int_Q |y|^{-1}dy=4c_0$，得到 $U(x)\le U_0+2c_0|x|^2$。于是 (3) 给出

$$
\sum_j|x_i-x_j|\le nU_0+7\sqrt n. \tag{5}
$$

## 3. 删点、求和与半开区间

在 $n+1$ 点的端点最优构型中删掉距中心最近的一点。所余构型对 $n$ 点的闭约束可行，结合 (5) 得

$$
V_n\ge A_{n+1}-A_n-(n+1)U_0-7\sqrt{n+1}.
$$

对 $N\le n<M$ 求和，用 (4) 估计 $A_M,A_N$。因此

$$
\sum_{n=N}^{M-1}V_n\ge \frac{D_0-U_0}{2}(M^2-N^2)-30 N^{3/2}. \tag{6}
$$

这里总误差至多 $5(M^{3/2}+N^{3/2})+U_0L/2+7L\sqrt M\le30N^{3/2}$。

写 $z_n=\log(\sqrt{\alpha n}\,T_n)$。由第 2 节的堆积估计，$0\le z_n\le 2/\sqrt n$。将 $\ell_n=\frac12\log(1+1/n)+z_n-z_{n+1}$ 代入，得

$$
\begin{aligned}
\sum_{n=N}^{M-1} n^2 \ell_n
&\le\sum_{n=N}^{M-1}\frac{n}{2}+N^2z_N-(M-1)^2z_M+
\sum_{n=N+1}^{M-1}(2n-1)z_n\\
&\le \tfrac14(M^2-N^2)+8N^{3/2}.
\end{aligned}
$$

最后一步只需 $2N^{3/2}+4L\sqrt M\le8N^{3/2}$。由 $p_0<0.3$，与 (6) 合并即得 (1)。当 $L\ge144\sqrt N/\delta$，(1) 的右端至少为 $\delta NL/4$。左侧各项均至多 $10(2N)^{3/2}<29N^{3/2}$，不满足 (2) 的项合计至多 $\delta NL/8$。故满足 (2) 的项至少有 $\delta L/(232\sqrt N)$ 个。零长度窗口无法满足 (2)。

由[论文 II](../polytopes/SeparationPolytopes.pdf) 的有限解析分段和单调性，在每一开段上把导数积分，并从内部趋于两个端点。即使右导数为负无穷，单调性和有限端值也保证相应反常积分收敛。左连续性给出

$$
V_n=D_n^{\rm jump}+n^2\int_{I_n} p_n(t)\,\frac{dt}{t}.
$$

下端点 $T_{n+1}$ 若有真跳也必须计入。上端点 $T_n$ 没有更大的可行间距，不能把容量消失计作真跳。式 (2) 加上 $x\le x_+$ 给出第 1 节的两项选择。

## 4. 正则端点窗口中的跨墙流

取 $n\ge10^4$，$t$ 为 $I_n$ 内的正则点，$p=p_n(t)$。定义

$$
D_*=\int_{-1/2}^{1/2}\bigl(U(0,y)-U_0\bigr)\,dy,\qquad
q_0=p_0-2D_*=0.13428685013\ldots .
$$

这里 $D_*=0.07166414986\ldots$ 的显式表达式见[接触图跨墙流](ContactFlow.md)第 3 节。沿正则路径选取最优构型 $X=X(t)$，使用该文第 1、2 节的平衡荷载和路径分解。为区别于端点值 $A_n$，这里将两个方向的完整跨墙路径流量记作 $\mathcal A_1,\mathcal A_2$。则

$$
\boxed{\quad
\frac{\mathcal A_1+\mathcal A_2}{n^2}
\ \ge\ p-q_0-\frac{165}{\sqrt n} .
\quad} \tag{7}
$$

特别地，若 $p>p_0-\delta$，则至少有一轴的完整跨墙路径流量除以 $n^2$ 后大于 $D_*-\delta/2-165/(2\sqrt n)$。

先说明此处无需假定全带上支撑。记 $S(X)$ 为无序距离和，$g_i=\nabla_i S$。固定 $t$，任意满足所有接触的一阶长度增量非负、所有贴墙点的一阶外法向速度非正的速度都给出可行短射线。因此 $\sum_i g_i\cdot v_i\le0$，由有限维线性不等式的择一定理，存在非负接触荷载 $w_e$ 及非负墙反力 $b_{i,\nu}$ 满足

$$
g_i+\sum_{j:\,ij\text{ 接触}}w_{ij}(x_i-x_j)/t
=\sum_{\nu:\,i\text{ 贴墙}} b_{i,\nu}\nu .
$$

沿 $X(t)$ 对活跃接触和墙约束求导，得到全部接触的长度导数为 1，全部贴墙点的外法向速度为 0。故任取满足平衡的荷载，都有 $\sum_e w_e=-F_n'(t)=pn^2/t$。由跨墙流的力矩恒等式及路径分解，

$$
\mathcal A_1+\mathcal A_2
\ \ge\ F_n(t)+pn^2-\sum_{k=1}^2\sum_i(-g_{i,k})_+ . \tag{8}
$$

下面给出误差的统一界。沿用第 2 节摊开的单元。每个站点 $x_i$ 周围，距离在 $[jt,(j+1)t)$ 的站点数至多 $16j+8\le24j$，$j\ge1$。这是将半径 $t/2$ 的不交开圆盘放入半径 $(j-1/2)t$ 和 $(j+3/2)t$ 之间的圆环所得。因而

$$
\frac1n\sum_{l\ne i}|x_l-x_i|^{-1}
\le \frac{24\sqrt2}{nt^2}\le30 .
$$

对非零向量 $u,v$，有 $\bigl\lvert u/|u|-v/|v|\bigr\rvert\le2|u-v|/|u|$。用此估计将梯度中的每个源摊开。自身单元贡献至多 $1/n$，再将摊开密度替换为方形均匀密度，误差不超过二者的 $L^1$ 距离。于是

$$
\max_i |g_i/n-\nabla U(x_i)|
\le 2(0.64/\sqrt n)\cdot30+1/n+5.2/\sqrt n
\le 44/\sqrt n.
$$

同一单位向量估计给出 $\operatorname{Lip}(\nabla U)\le4\sqrt\pi$，因为由分层积分

$$
\int_Q |x-y|^{-1}dy\le\int_0^\infty \min(1,\pi/r^2)\,dr=2\sqrt\pi .
$$

对 $(-\partial_k U)_+$ 应用 (3)，得到

$$
\left|\frac1{n^2}\sum_i(-g_{i,k})_+-\int_Q(-\partial_k U)_+\right|
\le (44+20\sqrt\pi)/\sqrt n\le80/\sqrt n .
$$

$U$ 关于每一坐标分别凸且偶。设 $B=\int_{-1/2}^{1/2}U(-1/2,y)\,dy$，则 $\int_Q(-\partial_k U)_+=B-U_0-D_*$。交换两积分变量可得 $\int_Q x\cdot\nabla U=D_0/2$。对向量场 $xU(x)$ 用散度定理，得 $2B=2D_0+D_0/2$。因此 $2(B-U_0-D_*)=D_0/2+q_0$。将此代入 (8)，再用 (4)，即得 (7)。

## 5. 端点压力的连续平衡模型

将中心化方形上的体力密度取为 $\nabla U$。与第 4 节平衡方程对应的连续压缩应力可取

$$
\Sigma(x)=(U(x)-U_0)I_2 .
$$

它是半正定矩阵场，满足 $\operatorname{div}\Sigma=\nabla U$，墙面牵引 $\Sigma\nu=(U-U_0)\nu$ 为非负标量乘外法向。它的总迹为 $\int_Q\operatorname{tr}\Sigma=2(D_0-U_0)=p_0$，每个方向的中线压缩流都是 $D_*$。更明确地，

$$
\Sigma(x,y)=
\begin{pmatrix}U(x,y)-U(0,y)&0\\0&U(x,y)-U(x,0)\end{pmatrix}
+
\begin{pmatrix}U(0,y)-U_0&0\\0&U(x,0)-U_0\end{pmatrix}.
$$

两项均为半正定。第二项散度为零，在每一行和每一列都给出从一面墙到对面的常量流，其总量为 $2D_*=p_0-q_0$。第一项在相应的中线法向通量为零。由此可见，端点所需的平均压力与跨墙流下界在连续静力平衡层面彼此相容。这里构造的是应力场，是否存在对应的离散最优构型及其正则运动，须另行研究。

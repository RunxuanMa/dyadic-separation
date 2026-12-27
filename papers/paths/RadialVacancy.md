# 全平面单缺口的径向权重与任意平移编号

**Summary.** An injective nearest-site assignment to **any translate** of the triangular lattice suffices for one-vacancy rigidity if every originally adjacent pair stays within $\sqrt3$. This removes the restriction on the translation in the combination of GenericPhase and ShortBonds. We give a proof for square-summable tails, using a large angle weight on the six radial rays, a small one on the other twelve rays, and an odd cubic correction to the two-point comparison on the ring. The bond restriction remains.

## 1. 定理

设 $s=\sqrt3$，$\Lambda$ 为单位三角格，$w_j=(\cos(j\pi/3),\sin(j\pi/3))$，下标按模六取。记
$$
              Z(u)=\max_j w_j\cdot u,\qquad H=\{u:Z(u)\le1/2\}.
$$
从 $\Lambda$ 去掉有限多个点，加入比删去的点少一个的点，其余点允许作平方可和位移。所得 $Y$ 两两距离至少一。若 $Y$ 等于 $\Lambda$ 去掉恰好一个点，称为平凡。

**定理 1.** 设有 $z\in H$ 的内部，使在 $\Lambda+z$ 取最近格点时无平局、无重号。若原相邻标号的像之间距离都至多为 $s$，则 $Y$ 平凡。这里 $z$ 可在整个六边形内部取值，无须趋近于零。

结合平行分支的 [GenericPhase 定理 1](https://github.com/RunxuanMa/dyadic-separation/blob/aedd2e4/papers/bulk-jumps/proofs/GenericPhase.md)，任何非平凡反例都有开集中的相位可逐面保向编号，并且**每一个**这样的内部无平局单射相位都出现长于 $s$ 的边。在 [OpeningBall](https://github.com/RunxuanMa/dyadic-separation/blob/e495de4/papers/bulk-jumps/proofs/OpeningBall.md) 与 [FourTransfer](https://github.com/RunxuanMa/dyadic-separation/blob/8693299/papers/bulk-jumps/proofs/FourTransfer.md) 中若从全局竞争者得到全平面反例，也须满足这个条件。尚未排除长边，因而不能据此解除删点结论的条件。

证明沿用 [Goel 第七节](https://hexagonmath.org/pdf/2611.01143v1) 的六点环与射线方法、平行分支的 [VacancyAngles](https://github.com/RunxuanMa/dyadic-separation/blob/c1759d1/papers/bulk-jumps/proofs/VacancyAngles.md) 和 [ShortBonds](https://github.com/RunxuanMa/dyadic-separation/blob/d18b2c5/papers/bulk-jumps/proofs/ShortBonds.md) 的角差方法。后者在零相位时处理整个最近格点六边形。平移后，若仍按**原格**算位移，则其模可能达到 $2/s$，而沿射线求和必须使用原格。下述权重与环上校正处理这个差别。

**定理 2.** 只要求有双射 $p\mapsto X_p=p+u_p$ 从 $\Lambda\setminus\{0\}$ 到 $Y$，且

* $\sum |u_p|^2<\infty$，每个不含原点的基本三角形（下称完整面）变形后保持正定向；
* 每条原单位边变形后的长度属于 $[1,s]$；
* 六环点满足 $Z(u_{w_j})\le1$，$Z(u_{w_{j+1}}-u_{w_j})\le1$。

则 $Y$ 平凡。位移的两个六边形条件只用于六点环。

从定理 2 推出定理 1 时，因 $z$ 在内部，充分远处编号不变，故按原格编号仍恰少一个点且位移平方可和。平移格坐标令缺号为零。由 $u_p\in z+H$，定理 2 的最后两种界都成立。为核对定向，三边在 $[1,s]$ 的三角形面积至少为 $s/4$。例如海伦公式的根号内量对三个边长平方各自凹，只须查八个顶点。因此最小宽度至少为 $1/2$。若仿射线性部行列式为负，其转置有负实特征值，向对应单位特征向量投影时新旧三点次序相反。位移投影极差至少为 $s/2+1/2>2/s$，与位移同在 $z+H$ 矛盾。定理 1 得证。

## 2. 三角形与射线

对完整面 $T$ 及其变形后边长 $a,b,c$，定义
$$
 \begin{gathered}
    E(T)=s|T'|-3/4,\qquad B(a)=2\arcsin(a/2)-\pi/3,\\
 R_a=\theta_a-\pi/3-B(a)+(B(b)+B(c))/2 ,
 \end{gathered}
$$
其中 $\theta_a$ 是新三角形内边 $a$ 的对角。三个 $R$ 之和为零。记六环点按次序的有向面积为 $\mathcal H$。由边界面积恒等式
$$
                  \sum_T E(T)=s(3s/2-\mathcal H).                 \tag{1}
$$
具体地，先在格图距离为 $r$ 的六边形内对完整面求和，内部边在鞋带公式中相消，内界为六环。可在 $m\le r<2m$ 取外界位移模之和为 $o(1)$，因为这 $m$ 圈总共 $O(m^2)$ 个点且位移平方和为 $o(1)$。外界面积差为 $o(1)$，线性项每个系数只涉及相邻两点之差，二次项由平方和控制。由 $E\ge0$ 即得 (1)。

格坐标用 $(i,j,-i-j)$，前两基向量夹角 $60^\circ$。令
$$
    Q(t)=.56|t|+.02(|t|-1)_+,\qquad
    W_p=\sum_{t\text{ 为 }p\text{ 的坐标}} Q(t)-1.12 .
$$
则 $W=0$ 在六环上，且任一格边的权差至多 $1.16$。非环顶点处六个正定向角之和为 $2\pi$。确实这是 $2\pi$ 的正整数倍，每个角至多 $2\pi/3$，若六角全等于这个上界，则六条邻边均长一，三步后邻点重合。

下面用到的角度加权恒等式是
$$
 \sum_T E(T)
  =\sum_T\left(E(T)+\sum_{p\in T} W_p R_p\right)
     +1.12\sum_{\rm 径向} B(l)
     +.02\sum_{\rm 侧向} B(l)
     +1.14\sum_{\rm 环边} B(l).                                    \tag{2}
$$
这里 $R_p$ 是顶点 $p$ 处的角差。从 $w_j$ 出发的射线分为沿 $w_j$ 的径向，和沿 $w_{j-1},w_{j+1}$ 的侧向。十八条射线没有公共边。事实上可向 (1) 左边加入 $\sum_{T,p\in T}W_p(\theta_p-\pi/3)=0$。代入 $R$，一条非环边 $PQ$ 的 $B$ 项系数为两侧对顶点权和减 $W_P+W_Q$。变化的两个坐标分别相消，不变坐标给 $Q$ 的二阶差分。该差分在零点是 $1.12$，在 $\pm1$ 为 $.02$，其余为零。去掉缺边和环边正好得到所述射线。环边只有一个对顶点，其权为 $1.14$。

无限求和可先将 $W$ 从上截断，再去掉截断。远处三边均趋于一，$E$ 于等边点对各边的偏导数均为 $1/2$，故由 (1) 得边长伸长之和有限，角度偏差和 $B$ 项也绝对可和。每个面的内角偏差之和及三个 $R$ 之和均为零，可先减去面内共同权值再用支配收敛。因三个 $R$ 的正部之和为其最大绝对值，有
$$
                E(T)+\sum_{p\in T}W_p R_p
                           \ge E(T)-1.16\max |R_p| .              \tag{3}
$$

### 单面估计

对 $1\le l\le s$ 令 $t=l-1,\ x=s-l$，定义
$$
 \begin{split}
 H_r(l)&=\min(.149t-.107t^2-.071t^3,\ .325x-.004),\\
 H_s(l)&=\min(.129t,\ .0098-.0115t-.0019t^2,\ .02x-.00066),\\
 H_*(l)&=\max(0,H_r(l),H_s(l)).
 \end{split}
$$
**引理 3.** 在 $[1,s]^3$，
$$
              E-1.16\max |R_p|\ge\sum_{l=a,b,c} H_*(l).          \tag{4}
$$
等号只在 $(1,1,1)$ 和 $(1,1,s)$ 的排列。证明与整数证书见第 4 节。

对这两种射线的付款分别有
$$
 \begin{split}
 H_*(l)+.56B(l)&\ge .795t,\\
 H_*(l)+.01B(l)&\ge .14\min(t,.07).
 \end{split}                                                       \tag{5}
$$
用 $B$ 在一处的三阶泰勒下界
$2t/s+t^2/(3s)+2t^3/(9s)$ 和在 $s$ 处的切线下界 $\pi/3-2x$ 即得，前者的余项非负。具体地，第一行减去 $.56B$ 的需求至多是 $H_r$ 的两项，第二行减去 $.01B$ 的需求至多是 $H_s$ 的三项。常数可用 $1.73205<s<1.73206$ 与 $3.14159<\pi$ 检验。对环边只用
$$
              1.14B(l)\ge .48(l^2-1)
$$
由 $B(l)\ge 2t/s$ 即知。

若一步原格向为 $e$，则 $e\cdot(u_{p+e}-u_p)\le l-1$。沿射线求和至无穷远，因位移趋于零，(2)–(5) 给出
$$
 \sum_T E(T)\ge 2\sum_j C_j+.48\sum_{\rm 环边}(l^2-1),             \tag{6}
$$
其中
$$
 C_j=.795(-w_j\cdot u_{w_j})_+
       +.14\sum_{e=w_{j-1},w_{j+1}}\min((-e\cdot u_{w_j})_+,.07).
$$
这里用到截断正部的次可加性。径向的系数保持至整个允许的伸长，侧向只需支付很小的一段。

## 3. 两端点估计

在一条环边 $w_j,w_{j+1}$ 上取四个投影
$$
  a=w_{j-1}\cdot u_{w_j},\qquad b=w_j\cdot u_{w_j},\qquad
  c=w_{j+2}\cdot u_{w_{j+1}},\qquad d=w_{j+1}\cdot u_{w_{j+1}} .
$$
记 $p=a+c,\ q=b-d+c,\ v=2(b-d)-a+c$。由定理 2 最后一项，
$$
 \max(|a|,|b|,|a-b|,|c|,|d|,|c-d|,|p|,|q|,|p-q|)\le1.
$$
环边平方长度 $l^2=(1+p)^2+v^2/3\ge1$。置
$$
 \begin{split}
 L(a,b)&=(2a-b)\big(.20+.035b-.21|b|+.06b^2-.055(2a-b)^2\big),\\
 C(a,b)&=.795(-b)_++
      .14\big(\min((-a)_+,.07)+\min((a-b)_+,.07)\big).
 \end{split}
$$
注意 $C(a,b)=C_j$，$C(c,d)=C_{j+1}$。这里的 $C_j$ 刚好计入从该环点出发的三条射线。

**引理 4.** 在以上四变量范围中
$$
 \begin{split}
  P={}&.75(b+d)+ad+bc-ac+C(a,b)+C(c,d)\\
      &+L(a,b)+L(c,d)+.48(l^2-1)\ \ge0,                            \tag{7}
 \end{split}
$$
除四数全零外严格。

**证明。** 记 $z_1=\max(|a|,|b|,|a-b|)$，$z_2$ 同理。先设 $z_1,z_2\le.02$。取 $L$ 的首项时，一端的线性与分段线性贡献
$$
 .55b+.4a+.795(-b)_++ .14((-a)_++(a-b)_+)
          \ge .4a+.105 z_1
$$
因为 $(-a)_++(a-b)_+\ge |a|-|b|$。又 $|u_{w_j}|\le2z_1/s$，另一端同理。由单位分离，$p\ge-2(z_1+z_2)^2/3$。混合项 $ad+bc-ac$ 是位移行列式乘 $s/2$，绝对值至多 $2z_1 z_2/s$。$L(a,b)-.20(2a-b)$ 的绝对值至多 $2z_1^2(.245+.28z_1)$。合并得
$$
                P\ge .105(z_1+z_2)-1.1(z_1+z_2)^2
$$
已足够。

其余范围用[整数区间程序](../../scripts/peak_paths/radial_sectors.cpp)。从 $[-1,1]^4$ 开始，对投影约束用各线性式的区间到零距离排除。写 $J=3(l^2-1)=3p(2+p)+v^2$。用 $p$ 的上界和 $v$ 的模上界求 $J$ 的上界，为负则排除。下界使用 $p$ 下界和 $-1$ 中的较大者，再用 $v$ 区间到零距离，所得结果与零取大。端点项合并首项后的 $.55 b+.795(-b)_+$ 的最小值在最靠近零处。高次项写成
$$
      t(.035 b-.21|b|)+.06 t b^2-.055t^3,\qquad t=2a-b .
$$
前两项作区间乘法，最后用 $t$ 的上界。三项混合乘积也作区间求和，截断正部均取自变量下界。

取 $S=2^{22}$，坐标单位 $1/S$，目标下界单位 $1/(1000 S^3)$。$b^2$ 在乘 $t$ 前回到坐标单位并向外取整，截断项做非负整数除法取下界。64 位有符号整数内用到的量绝对值小于 $10^5 S^2$，其余先提升到有符号 128 位，绝对值小于 $10^6 S^3$。未决时最长边二分，保留公共边界。共检查 2,932,555 个闭盒，含父盒，深度至多 36。除解析邻域与被排除的盒子外，均有严格正的下界。$\square$

**定理 2 的结尾。** 六式相加时，$L(c,d)$ 在下一条环边变为 $L(d-c,d)=-L(c,d)$。直接展开扇形有向面积，线性部分的切向项也在六式中相消，故
$$
 \sum P=s(\mathcal H-3s/2)+2\sum C_j+.48\sum_{\rm 环边}(l^2-1).
$$
由 (1)、(6)，右侧非正。引理 4 迫使六环点全不动。于是全部 $E=0$，由引理 3 每个完整面为单位正三角形或边长 $1,1,s$。后一种的长边不在环上，两侧均为后一种，正定向迫使两对顶点在长边的相反侧。两个面组成菱形，改用长度一的另一条对角线即可得到两个单位正三角形。沿共边连通的三角网从已固定的六环出发，全部顶点都是原格点。位移平方可和迫使外部编号不变，双射给出恰少一点。这证明定理 2。$\square$

## 4. 引理 3 的证明

这里给出[单面整数证书](../../scripts/peak_paths/radial_areas.py)的推导。可将边排序 $1\le a\le b\le c\le s$。令
$$
       J=4a^2 b^2-(a^2+b^2-c^2)^2,\qquad E=s\sqrt J/4-3/4 .
$$
$J$ 对各平方变量分别凹，在任意长方体上可取八角最小值作下界。

**钝角等号附近。** 考虑 $1\le a,b\le1.15,\ 1.72\le c\le s$。整个区域中
$$
                \partial_b E-1.16\max_i|\partial_b R_i|>.149.     \tag{8}
$$
为核验此式乘以 $b\sqrt J$，写 $T=\sqrt{J/(4-b^2)}$。面积导数乘后为 $s b^2(a^2+c^2-b^2)/2$，三个角差导数乘后为
$$
          2b(b-T),\quad c^2-a^2-b^2+bT,\quad a^2-b^2-c^2+bT .
$$
它们由余弦公式和 $B'=2/\sqrt{4-b^2}$ 求导得到。程序 corner 不用排序。$J$ 上界由首项上界减去括号内区间到零距离的平方给出。各项分别用端点，第一项绝对值用 $2b$ 上界乘 $|b-T|$ 上界。取 $S=10^{10}$，边长以 $1/S$ 为单位，$s$ 及所有平方根用整数平方根向外取整。检验共 2,591 个盒子，深度至多 19，均得严格下界。交换 $a,b$ 也成立。

当 $a=b=1$ 时所有 $R_i=0$，$E=s c\sqrt{4-c^2}/4-3/4$。在 $c\in[1.72,s]$ 此式随 $c$ 减小的增长率大于 $.7$，而 $H_*(c)\le .325(s-c)$。再分别增加 $a,b$，由 (8) 与 $H_*(l)\le .149(l-1)$ 即证，除起始等号外严格。

**正三角形等号附近。** 在 $[1,1.001]^3$ 有 $1.732<\sqrt J<1.75$。上述导数式及轮换给出每个面积偏导数大于 $.49$，各角差偏导数绝对值小于 $.03$。由 $.49-1.16\cdot.03>.149$ 从 $(1,1,1)$ 逐边增加可得。

**其他位置。** 在 $[1,s]^3$（也允许 $s$ 向上放宽 $1/S$），有 $\sqrt J>1.69$，仍由八角检验。上述导数式给出 $|\partial_b R_i|\le2.5$。例如对自身角用 $2b/\sqrt J-2/\sqrt{4-b^2}$，异指标用分子区间 $[-3.063,1.063]$ 除以 $b\sqrt J$ 再加 $1/\sqrt{4-b^2}$。取各边区间的中点向下取整到 $1/S$，其到盒内点的最大 $\ell^1$ 距离记为 $r$。只须在这个样点把角差绝对值算到足够精度，再加 $2.5r$。

弦长 $|1-\exp(iR_c)|$ 为下面两数之差的模，
$$
      \frac{a^2+b^2-c^2+i\sqrt J}{2ab},\qquad
           \frac{1+i s}{2}\,z_c^2\overline{z_a z_b},\qquad
                 z_l=\frac{\sqrt{4-l^2}+il}{2}.
$$
第一数的平方根下取整造成误差至多 $1/S^2$。第二数五个因子各下取整，模至多一，各误差至多 $1/(2S)$。所得模再取整加 $5/S$ 即为上界 $t$。由余弦公式和 $2\arcsin(1.75/2)<2.14$，有 $|R_i|<2.2$，故弧长不超过弦长的 $1.26$ 倍。若 $t\le.6$，改用上界 $t+.046t^3$。事实上 $2\arcsin(t/2)$ 的一次项以外各项系数为正，除去一次项再除以 $t^3$ 后最大在 $.6$，该端点用 $\sin(.3+.023\cdot .6^3)>.3$ 即知，可由五次减七次的泰勒下界检验。

程序 check 在每盒用 $J$ 的下界、$H_*$ 表达式各项的相应上界、三个角的最大弦长上界与半径误差检验 (4)。最长边二分，各子盒都保留公共边界。共 45,891 个盒子，深度至多 41，其中 1,924 个由排序排除，98 个落入上述两等号邻域，20,924 个由严格比较通过，其余是被细分的父盒。这证明引理 3。$\square$

## 5. 复算与边界

在仓库根目录运行
```bash
python3 scripts/peak_paths/radial_areas.py
g++ -std=c++17 -O2 -Wall -Wextra -Wconversion -Werror \
  -fsanitize=undefined -fno-sanitize-recover=all \
  scripts/peak_paths/radial_sectors.cpp -o /tmp/radial-sectors
/tmp/radial-sectors
```

本稿完成时，平行分支也已独立得到 [MoveHole 定理 1](https://github.com/RunxuanMa/dyadic-separation/blob/9c330cc/papers/bulk-jumps/proofs/MoveHole.md)。该证明移动未用标号，并先对环面积作估计。这里的定理 2 允许只在环上控制投影，不要求预先知道孔内没有点，证明中也不改变编号。两个论证共有的剩余限制是格边长度。实际长于 $s$ 的标号边未必是 Delaunay 边，不能直接用 [VacancyDegrees](../square/VacancyDegrees.md) 中的 Delaunay 长边数代替它们的条数。

# 第一深窗中必须由整链最小流承担的部分

[AllExterior](AllExterior.md) 的估计可达每个固定孔外紧集，还不能对缺格处的位移差直接使用。本篇沿孔外切口把这些项全部转到有标号的点上，由 [GrazingPorts](GrazingPorts.md) 分别处理。在所述起始损失与点数范围内，真跳处的非零自应力必有整链最小流的正比例下界。对高压正则点，若该下界失败，斜切线上必须有正量的传力来自逐边趋零的切向荷载。

## 1. 结论

使用 AllExterior §1 的条件。特别地，这里取的是 [FirstClean](FirstClean.md) 起始值之后损失 $o(1)$ 的真实闭值最优者，$B_y=1$，$M\le C_0 m^{-\nu},\ 5/32<\nu<1/6$，允许实际体力系数为零。固定子列极限
$$
   G=\lim mg\in[c_0,.51],\quad \beta=G/\sqrt3,\qquad
                         1.28\le\bar E=\lim E\le1.31 .
$$
$D$ 是固定小正孔的半高（$w$ 坐标）。令 $B_{\rm path}=\sum_P r_P$，含所有 $m$ 步左右贯穿链，最小水平力计入两端墙。按 [TipBalance](TipBalance.md)，两种横力除以 $m$ 都一致有界。下文可再抽子列使它们收敛。取四个斜切点的固定小横宽 $a$，允许各自取不同的数，记
$$
        L_\angle=\sum_{\rm 四处}
            \omega_0\{a\le|x|\le 2a,\ y=0\}                       \tag{1}
$$
为 GrazingPorts (3) 所取的极限量，坐标各自旋转。可沿同一子列取完这有限组可数多测度。

**定理 1**　有绝对常数 $C$ 及可依赖这些固定横宽和参数带的 $C_a$，使
$$
 \boxed{\quad
     1\le \frac{\bar E G}{2}\lim\frac{B_x+B_{\rm path}}m
                                +2\beta+C D+C_a L_\angle .
       \quad}                                                     \tag{2}
$$
对非负自应力，(2) 中可**删除** $C_a L_\angle$，不要求 (1) 为零。因此若为自应力或 (1) 为零，则
$$
 \boxed{\quad
   \lim\frac{B_x}m\ge \frac{1-2\beta-C D}{\bar E G},\qquad
   \lim\frac{B_{\rm path}}m\ge
                        \frac{1-2\beta-C D}{\bar E G}-\frac14 .
       \quad}                                                     \tag{3}
$$
对充分小的固定正孔，右侧分别大于 $.60,.35$。当 $4m^2-3k^2=1$，则 $G=1/8$，分别大于 $5.20,4.95$。这些小数不指定可用的最大孔面积。

有一个不依赖抽取压力极限的说法。对 FirstClean 推论 2 的真跳选择，每份自应力除以上墙反力后，均必须有 $B_{\rm path}>.35m$，对于上述奇网格可改为 $4.95m$，只要求网格充分大和孔带充分靠近零。无跳选择中，若有归一化的真实平衡使这个下界沿序列失败，则在**任一组**充分小的固定横宽上，按 (1) 抽极限后至少一个斜切点给出严格正的质量。这些结论没有用间距端点的跳幅，也没有把正的链荷载当作刚性。

## 2. 一圈有标号的截口

只在本节用 $K_m$ 表示当前连续孔。取开六边形
$$
                 \mathcal H=\{|w|<D,\ |\xi|+|w|<R\}
$$
及相应的 $\mathcal H_m$。$K$ 和 $\partial\mathcal H$ 只在六个切点相交。严格凸性和对称性给出每个切点在相应边的**相对内部**。例如在第一象限，$0<q<D$ 时 $\xi=R-q$，水平切点则用 $R>D$。这些位置随参数收敛。

在 $\operatorname{int}\mathcal H$ 的任一固定紧集上，单位坐标应力迹趋零。事实上在中央开带用 [VerticalCone (7)](VerticalCone.md) 的局部极限和 [StressRatio §2](../../paths/StressRatio.md)，孔内及孔边没有质量，余处三个晶向都穿孔。故在那里
$$
                m^{-1}\sum_{e\ {\rm 遇紧集}}l_e=o(1)             \tag{4}
$$
（可取稍大的内部紧集）。因此在任何固定长度的横截线位置区间，或在厚度固定的距离管中选一条等距线，能使穿过的总荷载为 $o(1)$，只要所计的相交部分留在该紧集中。逐边投影或用距离函数的一 Lipschitz 性即可。取光滑弧时只须估计碰到弧的边，不需要逐个交点求和。

具体作法如下。在六个切点取 GrazingPorts 选定的局部坐标和两条侧线。取 $a$ 小到各小块互不相交且只靠近六边形的一条边，$0<h\le c a^2$，可再减小 $c$。用 $x_\pm,y_\pm$ 如该文。孔边的局部图为 $y=b_m(x)$，有 $-C x^2\le b_m(x)\le-c' x^2$。沿法线将整个孔扩大距离 $\epsilon_m\in[\epsilon,2\epsilon]$，$\epsilon>0$ 固定充分小，相应的图为 $b_{m,\epsilon_m}$。在 $x_-\le x\le x_+$ 用两条竖段及 $y=y_+$ 的横段替换扩孔边界，竖段各自从 $b_{m,\epsilon_m}(x_\pm)$ 到 $y_+$。可以取
$$
           b_{m,\epsilon_m}(x_\pm)<-3h,\qquad
                      b_{m,\epsilon_m}(x)<y_+ .
$$
先取 $h$ 再取 $\epsilon$。所得围域记为 $U_m$，包含 $K_m$ 及其 $\epsilon$ 邻域。全部边界在固定孔外紧集。

竖段在 $[y_-,y_+]$ 以外的部分留在 $\mathcal H$ 的内部紧集，余下未替换的扩孔边界亦然。取侧线时可按 (4) 同时使这些额外竖段的穿边总荷载 $o(1)$。例如在与侧线相应的全部位置上先计入从 $-C'(2a)^2$ 到 $-h$ 的边，不必用 $\epsilon_m$ 决定位置。该条件只再去掉比例 $o(1)$ 的位置。对未替换的其余弧再平均选择 $\epsilon_m$。有固定底隙的晶向切口按 GrazingPorts §2 处理，条带上端横段总荷载 $o(1)$。因此除 (1) 所用四处侧口及水平两处侧口外，整个边界的穿边总荷载都是 $o(1)$。若有步交过不止一段，除已付的小量外亦只能遇一个侧口，因为不同侧口相距有固定正下界。上下角另一侧的相交费用已计入，也可给各低荷载段附加一格的切向缓冲。

## 3. 功恒等式

取 [OuterWork §4](OuterWork.md) 的 $W_i^*=(X_i-z_i)/g$，$z_i$ 为最近参考格点，墙点法向强制取相应参考墙坐标。外部紧集上与实际标号相同。由 [ReverseHeights (1)](ReverseHeights.md) 及 $O(m)$ 个墙点的有界改动，
$$
          \sum|W_i^*|\le C m/g,\qquad
                   \sum |f_i|\,|W_i^*|=o(1).                     \tag{5}
$$
用 $W^*$ 测试全部平衡，四墙功为 $1-\sigma/g-(\sigma/g) B_x$，故
$$
                 1=\frac{\sigma}g B_x+
                       \sum_e l_e d_e\cdot\Delta_e W^*+o(1).      \tag{6}
$$
分出两端均在 $U_m$ 内的边。这些边的**有符号**和等于
$$
        \sum_{i\in U_m,\ j\notin U_m} l_{ij}
                          (X_j-X_i)\cdot W_i^*
                         -\sum_{i\in U_m}f_i\cdot W_i^* .          \tag{7}
$$
这只是在内部顶点上测试平衡，没有在其中假设最近格点相邻。按 (5) 及 §2，(7) 是六个 GrazingPorts (1) 之和加 $o(1)$。侧口向右的步在右截口给正号，在左截口给负号。

所有余边（**含穿边**）都在一个固定孔外紧集上，它们各自贡献 $g l_e|\Delta W|^2/2$。余力 $\widehat l_e$ 部分由 AllExterior (1) 支付 $2\beta+C D$。最短链上每一步有 $d_{e,x}\ge1-\sigma$，在此紧集上其参考步确为向右单位步，故加回的项不超过
$$
     \frac1g\sum_P r_P\sum_{e\in P}
                  \frac{1-d_{e,x}}{d_{e,x}}
        \le \frac{\sigma}{g(1-\sigma)} B_{\rm path}.              \tag{8}
$$
第二个和在放大时才计入其余链步。由 $B_{\rm path}\le B_x=O(m)$，去掉 $1/(1-\sigma)$ 只加 $o(1)$。

对自应力，六个侧口由 GrazingPorts 定理 1 前两项给出非正的上极限。一般情形对四个斜口使用其 (4)，对每个固定 $j,h$ 先令 $m\to\infty$，得到
$$
    1\le \frac{\bar E G}{2}\lim\frac{B_x+B_{\rm path}}m
       +2\beta+C D+
           C_a\sum_{\rm 四处}\omega_{\tau_j}
                         \{a\le|x|\le2a,\ |y|\le2h\}.
$$
$C_a$ 仅需控制两侧固定紧集的 $W$ 及线位置平均，故不随 $h,j$ 改变。先令 $h\downarrow0$，再令 $j\to\infty$ 得 (2)。此处各次使用的围域可以不同，已取定子列的横力极限及 GrazingPorts (3) 的侧带测度不随围域选择改变。

最后 $B_{\rm path}\le B_x$，并且
$$
        0\le B_x-B_{\rm path}
                \le F+\frac{\ell(1+F)}{2(1+\sigma)}
                    \le m/2+o(m)
$$
由 [IntegerPaths (1) 证明](IntegerPaths.md) 中至少 $m+1$ 步的余路，每单位流的代价至少 $2(1+\sigma)$。这给出 (3)。当 $D\downarrow0$，第一项最小值在 $G=.51,\ \bar E=1.31$ 处大于 $.61$，$G=1/8$ 时大于 $5.22$。故可固定充分小的正孔紧带获得所述严格下界。$\square$

**还缺的判别。** (2) 是必要条件。它没有证明高压正则平衡不可能带有与自应力一样大的整链最小流。它也没有证明在一个原子上取到正的轻载质量就有正的端口功。即使前两种压力的分布不同，仍要回到同一有限点数的闭值和右迹作比较。

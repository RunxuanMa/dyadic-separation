# 在四面墙都保留正系数的离散压力测试

以下是 [OpeningRates](OpeningRates.md) 的外部估计。用给定势的导数测试速度。所有外部格邻都有正权，短排两端没有虚设水平墙力。所构造的权可落在未接触的格邻上，不能作为原网的真实平衡。

## 1. 条件和结论

沿用 [AnnularPairs (1)](AnnularPairs.md) 的 $X_i,v_i,D_{ij},r_i,V,A$，设 $\ell=m+O(1/m)$。有实函数 $H$ 定义在单位方形的固定邻域，及向量 $F_i$。允许随 $m$ 变化。作下列一致假设。

* $H$ 一阶连续可微，梯度有界且等度连续，孔 $K=\ell\{H\le0\}$。对充分小的 $t\ge0$，$\{H\le t\}$ 是非空闭凸集，含于方形中心半径 $.05$ 的盘内。记 $H_i=H(X_i/\ell)$。在孔外 $H(x)$ 与 $x$ 到 $\{H\le0\}$ 的距离可比。在站点上 $F_i=\nabla H(X_i/\ell)+o(1)$ 一致成立。
* 固定足够小的 $\epsilon>0$。在 $H\ge\epsilon/4$ 区域有完整的三角格匹配，含四墙及角点。参考格为
$$
  Q_{ij}=(i/2,\alpha j),\qquad 0\le i\le 2m,\quad 0\le j\le k,\quad
       i+j\equiv e\bmod2,\qquad \alpha=\sqrt3/2,\quad
                       \alpha k=m+O(1/m).
$$
其中 $m,k$ 为整数，$e=0$ 或 $1$。匹配的物理误差至多 $C_\epsilon/m$。这里既要求所用外区无缺标号，也要求无额外站点，在 $H=\epsilon/4$ 处的固定格距缓冲可只要求在更外侧。从此用单下标 $i$ 表示站点及其对应 $Q_i$。
* 取 $\mathcal E$ 为两端 $H_i\ge\epsilon/2$ 的参考单位格邻。墙标记 $w$ 只在参考坐标 $x=0,m$ 或 $j=0,k$ 时给出，角点两个标记分别计。$\nu_w$ 为相应外法向。写
$$
  B=m\sum_w|\nu_w\cdot v_i|,\quad
  A_{\rm out}=\sum_{\substack{ij\in\mathcal E\\
                    \min(H_i,H_j)\ge 5\epsilon/2}} r_{ij}|D_{ij}|,\quad
  P_{\rm out}=\sum_{\mathcal E} r_{ij}(D_{ij})_+
                          +m\sum_w(-\nu_w\cdot v_i)_+ .
$$

选光滑函数 $\chi$，取值在 $[0,1]$，在 $u\le\epsilon$ 为零，在 $[2\epsilon,3\epsilon]$ 等于 $1/2$，在 $u\ge4\epsilon$ 等于一，且非减。记 $\phi(u)=\int_{-\infty}^u\chi(t)\,dt$。

**定理 1。** 在上述条件下
$$
 \boxed{\begin{aligned}
    -\sum_i\chi(H_i) F_i\cdot v_i
        &\le C P_{\rm out}-c(A_{\rm out}+B)+o_\epsilon(1)(A+V),\\
       \sum_{H_i\ge3\epsilon}|v_i|&\le C(A_{\rm out}+B) .
 \end{aligned}}                                                    \tag{1}
$$
常数 $C,c>0$ 可不依赖 $\epsilon$，小量指固定 $\epsilon$ 后 $m\to\infty$，对速度一致。第一式保留了所有格邻两端的相对运动，正则最优支上的活跃行在这里会自动取零。第二式不要求速度在实际贴墙处为零。

## 2. 固定块内的格网和误差

在外区任意固定大小的方块内，每个近邻点对的速度投影差都可以用稍大块内的格邻投影差估计。具体地，两个距离至多 $100$ 的点只须用其半径 $400$ 邻域内的初等三角形。每条排隙两排间的三角形依次共边，直到两侧的最后一条斜格边。相邻排隙通过公共排的每条水平边共边。朝墙角移动时至多先向内移两格取有公共边的三角形。因而两个点都在一条共边片链中，可先在相应排隙走到二者横坐标之间的一小段，逐排向目标走，每进入新排隙都可在该段及两侧两格中选公共水平边，再走到目标点。片数及扩大半径有绝对上界。这里用两点参考位置相距至多 $101$。对任一固定块同样可用带固定余量的连通三角片群，片数可依赖块径。

每片近似正三角形，速度离某个刚体速度的误差至多为三边 $|D_{ij}|$ 和乘常数。共边两端确定刚体速度，沿链传递即可。特别在有上述缓冲时
$$
 |D_{ij}|\le C\sum_{\rm 附近格邻}|D_{pq}|\qquad(d_{ij}\le100).     \tag{2}
$$

再有只按固定 $\epsilon$ 取极限的两个小量
$$
 \sum_{\mathcal E}|v_j-v_i|=o_\epsilon(1)(A+V),\qquad
 \sum_{\text{距实墙至多三}} |v_i|=o_\epsilon(1)(A+V).               \tag{3}
$$
给出细节以免误用 $L^1$ 梯度估计。先固定大常数 $M$，把参考矩形按横纵边长在 $[M,2M]$ 内的块剖分。与所用边或墙带相交的每块略扩大，仍在匹配区。按上面的片链作一次共同刚体拟合，块内及一格缓冲的逐点误差至多 $C_M\sum |D_{pq}|$，只求附近格邻之和。对刚体速度 $U(x)=u+\omega Jx$，块上
$$
    \sup |U|+M|\omega|
         \le C M^{-2}\sum_{\text{块内}}|U(X_i)| .
$$
确实可在块内两个分开的固定比例小方块各选一个模至多右侧常数倍的点，由距离下界确定转速和全块上界。两种和中，前一种每边对刚体项至多 $|\omega|d_{ij}$，后一种每块至多 $CM$ 个点。故总量均至多
$C V/M+C_M A/(c\epsilon m)$，所用扩大块重数有界，$r_i\ge c\epsilon m$。先让 $m$ 趋于无穷，再让 $M$ 增大，得到 (3)。

## 3. 墙、角及普通点的系数

记 $d^0_{ij}=Q_j-Q_i$。在 $\mathcal E$ 取对称系数 $b_{ij}$，水平边在首、末排为 $1/2$，斜边有端点在参考竖墙时为二，其他边为一。对完整星及在方形边界自然截断的星，暂不作 $H$ 截断，有
$$
        \sum_j b_{ij}d^0_{ij}=-\sum_{w\text{ 在 }i} b_w\nu_w.       \tag{4}
$$
其中 $b_w$ 如下。

| 标记 | $b_w$ |
|---|---|
| 竖墙长排端点，不在首末排 | $3$ |
| 真角点的竖墙标记 | $3/2$ |
| 水平墙，短排的左右端点 | $3\alpha$ |
| 水平墙，其余点含真角点 | $2\alpha$ |

例如在短排的左端点，横向一条水平边向右，左右两斜边在每个相邻排隙给出 $-2/2+1/2=-1/2$。若在首末排，水平系数正好减半。该点不使用竖墙标记。长排左墙端每个排隙有一条向右斜边，乘二贡献一。其余点及反射按相同向量相加即得表。离墙超过两格的点还有 $\sum_j b_{ij}d^0_{ij}(d^0_{ij})^{\mathsf T}=3I$。

令 $p(q)=\ell\phi(H(q/\ell))$，边权及墙权为
$$
      w_{ij}=\frac23 b_{ij}p((Q_i+Q_j)/2),\qquad
      w_w=\frac23 b_w p(Q_i).                                     \tag{5}
$$
凡是非零边权，两端都远离 $H=\epsilon/2$ 的截断。用中点展开、(4) 及二阶矩得
$$
 \sum_j w_{ij}d^0_{ij}=\chi(H_i) F_i-
           \sum_{w\text{ 在 }i}w_w\nu_w+e_i,\qquad
    |e_i|\le o_\epsilon(1)+C{\bf1}_{\operatorname{dist}(X_i,\partial[0,\ell]^2)\le3}.
                                                                    \tag{6}
$$
内点一次项系数是 $(2/3)(1/2)3=1$。近墙只要求这一阶项有界。内截断之外的站点可把未定义的项置零。权均非负，$w_{ij}\le C r_{ij}$，$w_w\asymp m$，在 $A_{\rm out}$ 所用边有 $w_{ij}\ge c r_{ij}$，因为 $\phi(u)\ge (u-2\epsilon)/2$ 于 $u\ge 2\epsilon$。

将 (6) 乘 $v_i$ 后相加，得到
$$
 -\sum_i\chi(H_i) F_i\cdot v_i
       =\sum_{\mathcal E}w_{ij}D_{ij}
               -\sum_w w_w\nu_w\cdot v_i+o_\epsilon(1)(A+V).      \tag{7}
$$
两项误差分别是 (6) 的误差和以实际单位方向替换参考方向的误差。后者逐边权乘方向差为 $O_\epsilon(1)$，故二者都由 (3) 控制。用 $q=2q_+-|q|$ 得 (1) 第一式。$\square$

## 4. 只用外层和墙法向速度固定刚体项

取 $K'=\ell\{H\le 11\epsilon/4\}$，$\Omega=(0,\ell)^2\setminus K'$。在 $\overline\Omega$ 附近用 [WeightedKorn §4](WeightedKorn.md) 的半径四加权刚体场 $u$。所用邻域在 $H>5\epsilon/2$，包括固定格距的缓冲。覆盖半径二由外区格匹配直接保证，近墙仍可取最近排及最近列。局部三点拟合用该文 §4 或本篇第 2 节，结合 (2) 可得
$$
 \int_\Omega\operatorname{dist}(x,K')|\operatorname{sym}\nabla u|\,dx
       \le C A_{\rm out},\qquad
 \int_{\text{距墙}<.1\ell}|\operatorname{sym}\nabla u|\,dx
       \le C A_{\rm out}/m .
$$
第一式用 $K'\supset K$，第二式用该带中 $r_i\ge c m$。由 [WeightedKorn (7)](WeightedKorn.md) 存在一个刚体速度 $U$，使 $\int_\Omega|u-U|\le C A_{\rm out}$。该连续不等式对这里的 $K'$ 一致，因为它只用闭凸孔与外侧固定圆盘群的余量。其证明将每个 $x$ 连接到支撑平面外的一个固定小圆盘，沿段走过比例 $t$ 时离孔至少 $c t\ell$，所以权仍为一次距离。按半径 $1/4$ 的不交小球从连续场回到实际点，和该文 §4 末段相同，得
$$
        \sum_{H_i\ge3\epsilon}|v_i-U(X_i)|\le C A_{\rm out}.         \tag{8}
$$

特别需要的是墙上的强一个尺度。对任一侧墙 $\Gamma$，
$$
 \int_\Gamma |u-U|\,ds
       \le C\left(\ell^{-1}\int_\Omega|u-U|
                       +\int_{\text{距墙}<.1\ell}|\operatorname{sym}\nabla u|\right)
       \le C A_{\rm out}/m .                                      \tag{9}
$$
将每面墙对半分，在各半上选两个固定线性无关的向内单位方向，切向分量均朝墙的中点。对每个方向 $e$，从墙向内走 $.03\ell$ 至 $.05\ell$ 并平均，沿段积分 $(u-U)\cdot e$ 的方向导数 $e^{\mathsf T}(\operatorname{sym}\nabla u)e$。再对出发点积分，面积换元的 Jacobian 为法向分量的模，可统一离零。合并两方向即得 (9)。

每个墙标记在参考墙上的对应位置移至实际墙（沿墙切向也可按两墙长之比缩放），与 $X_i$ 相距 $O_\epsilon(1/m)$。取其附近长度 $1/4$ 的墙段，遇角改成单侧。注明这一小位移的原因是不能把一般刚体转动在两个不同点的值当成相同。设 $U_i$ 为由邻域实际点拟合的刚体速度。用 (9) 和局部构造，$U_i-U$ 在该段的平均模控制 $|(U_i-U)(X_i)|$ 到绝对倍数，因为一条线段上两个不同点已确定刚体速度。$U_i-u$ 在该段的模以及 $|v_i-U_i(X_i)|$ 均由附近格邻 $|D_{jk}|$ 的和乘常数控制。各段及其邻域重数有界，得
$$
                     \sum_w|v_i-U(X_i)|\le C A_{\rm out}/m .       \tag{10}
$$
在左墙上选相距至少 $\ell/3$ 的两个固定比例小段，各选 $|\nu_w\cdot U(X_i)|$ 最小的标记，再在下墙选一个。每段有 $\gtrsim m$ 个标记，由 (10) 和 $B$ 的定义，三个值的模都至多 $C(A_{\rm out}+B)/m^2$。左墙两值控制转速乘 $m$ 及水平平移，下墙一值再控制竖直平移。因此 $\sup|U|\le C(A_{\rm out}+B)/m^2$。结合 (8) 得 (1) 第二式。$\square$

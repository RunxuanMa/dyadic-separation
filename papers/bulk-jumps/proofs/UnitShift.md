# 互素异奇偶格上的一格水平平移

[FourOrbits](../../paths/FourOrbits.md) 采用沿横方向走两个格距的 $Z$ 步。这里在离散原函数上把步长减半。物理上这会换棋盘格的奇偶性。要用一格，须在折叠到一个周期的同时处理两种格，尤其要重新计入墙上的切向项。

## 1. 公式

取 $M,k$ 互素、异奇偶，$M/k=\sqrt3+O(k^{-2})$。令
$$
 N=2Mk,\quad L'k+R'M=1,\quad 0<L'<M,\quad H=L'k=Z/2,\quad
 N_0=Mk,\qquad z_k=H/N_0=z+O(k^{-2}),
$$
其中 $0<z<1$ 是有界型无理数。用 [InfiniteJumps (4)](../../square/InfiniteJumps.md) 的 $P_m$，允许其中 $v=1/2+O(k^{-2}),\ b=1/\sqrt3+O(k^{-2})$，含全部墙切向项。置
$$
 \begin{gathered}
 c_1=(1-1/\sqrt3)(\sqrt2-1+\log(1+\sqrt2)),\quad
 p_m=(P_m-\min P)/c_1,\quad t_m=(m+1/2)/N,\quad
 \eta_k=\sqrt{\log k/k},\\
 f(y)=\{y\}-1/2,\qquad g(t)=f(2t)+f(2t+z).
 \end{gathered}
$$

**定理 1**　若物理位置离所有墙的单位距离有固定正下界，则
$$
       p_{m+H}+p_{m-H}-2p_m
          =g(t_m)-g(t_m-z/2)+O(\eta_k^2).                         \tag{1}
$$
若 $p_m=O(1)$，则 $|j|\le\sqrt k$ 时一致有
$$
       p_{m+jH}-p_m
            =\sum_{i=0}^{j-1}g(t_m+iz/2)
                         +O(|j|\eta_k+j^2\eta_k^2).                \tag{2}
$$
负向采用有向和。由 [InfiniteJumps §2.1](../../square/InfiniteJumps.md)，$p_m=O(1)$ 已保证物理位置远离墙。另在此条件下有
$$
          |P_{m+r}-P_m|\le C |r|/\sqrt k\quad(|r|\le\sqrt k).     \tag{3}
$$
将 (2) 的 $j$ 取二，首项是 $f(2t_m)+2f(2t_m+z)+f(2t_m+2z)$，与 [EvenReturns (8)](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/papers/paths/EvenReturns.md) 吻合。这里 (2) 对奇数步也适用。

## 2. 一个周期内的方向平均

由于一个边长为奇数，另一个为偶数，半周期 $N_0$ 保持原函数，见 [Populations §2](../../paths/Populations.md)。用
$$
                  i=m\bmod M,\qquad l=m\bmod k
$$
代表这个周期，取 $0\le i<M,\ 0\le l<k$。$m\mapsto m+H,m+1-H$ 分别把 $i,l$ 加一。对每个位置独立地取与它同奇偶的格作方向平均：
$$
 W(i,l)=\frac1n
    \sum_{\substack{0\le a\le M,\ 0\le b'\le k\\
                            a+b'\equiv i+l\bmod 2}}
    \mathcal K((i-a)/M,(l-b')/k),\qquad
    \mathcal K(r)=r/|r|\ (r\ne0),\quad\mathcal K(0)=0 .
                                                                    \tag{4}
$$
两种格都有 $n=(M+1)(k+1)/2$ 个点。令 $W_x=0$ 于 $i=0$，$W_y=0$ 于 $l=0$，其余分量不变。则
$$
       \Psi_m=P_m-P_{m-1}
        =(1+\mathbf1_{l=0})W_x(i,l)/v+
                               (1+\mathbf1_{i=0})\,2b W_y(i,l).   \tag{5}
$$
这是精确公式。事实上在两周期环面中，超过第一个横周期时，折回正方形中的横指标是 $M-i$，方向的横分量也取反。把平均中的每个横指标同时换成 $M-a$，就得到位置 $i$ 的平均。纵坐标同理。最终格点的奇偶性必定与 $(i,l)$ 相同，因此正好得到 (4)。墙上法向和切向的操作也与此相容。在角点两个分量均为零。

这一表示的关键是改用差 $(r,t)=(i-a,l-b')$ 后，求和范围是
$$
                   [i-M,i]\times[l-k,l],\qquad r+t\text{ 偶}.
$$
奇偶约束与当前位置无关，所以在不卷绕处一格差分就能消去整片重叠区域。

## 3. 混合差分的角点项

用 $\nabla_x,\nabla_y$ 表示上述一格向前差分。令 $D_m=-\nabla_x\nabla_y P_m$，则
$$
 \begin{split}
 D_m&=P_{m+H}+P_{m+1-H}-P_{m+1}-P_m,\\
 D_m-D_{m-1}&=-\nabla_x\nabla_y\Psi_m.
 \end{split}
$$
第一行和横向二阶差分的差是 $\Psi_{m+1-H}-\Psi_{m+1}=O(1/k)$，在离墙固定距离的区域成立。用 (4) 的端列消去即可。

设
$$
         a_x=2c_0,\qquad a_y=2c_0/\sqrt3,\qquad
         c_0=\tfrac12(\sqrt2-1+\log(1+\sqrt2)).
$$
在模 $(M,k)$ 的角点附近，横向平均除以 $v$ 在 $i=-1,0,1$ 依次为 $a_x,0,-a_x$，误差 $O(1/k)$。纵向相应为 $a_y,0,-a_y$。这是单位方形上方向平均的黎曼和，用离奇点 $r$ 处导数 $O(1/r)$、最近有界个格点直接估计，两个棋盘格同样成立。

先看没有负号的 $\nabla_x\nabla_y\Psi_m$。普通分量的主项在角点只随一个坐标变化，混合差为 $O(1/k)$。两份额外切向项的主项如下：
$$
 \begin{array}{c|rr|r}
    (i,l)& \text{横分量}&\text{纵分量}&\text{总和}\\\hline
   (-1,-1)&-a_x&-a_y&-a_x-a_y\\
   (-1,0)& a_x&-a_y&c_1\\
   (0,-1)&-a_x& a_y&-c_1\\
   (0,0)& a_x& a_y&a_x+a_y
 \end{array}                                                       \tag{6}
$$
四个指标分别为 $-1,-H,H-1,0$ 模 $N_0$。第一项与末项在相邻指标处抵消。保留中间两项并计负号，$D_m$ 每圈在 $-H$ 与 $H-1$ 分别改变 $-c_1,c_1$。

### 其余各项的弧和误差

给出和 [PhaseCodes §3](https://github.com/RunxuanMa/dyadic-separation/blob/a800eaa/papers/paths/PhaseCodes.md) 的两格估计平行的一格证明。把 (6) 的主项扣除后，对指标圆中任意弧，余项之和与弧长比例乘总和之差为 $O(k^{-1}\log k)$。

* 当两轴都不在过墙位置，即 $i\notin\{-1,0\}$ 且 $l\notin\{-1,0\}$，(4) 的混合差分只剩至多四个角上的核值除以 $n$。沿每一行按 $i$ 的奇偶分为两个序列，各角是否出现便固定。每项及一条子行上的总变差都是 $O(k^{-2})$，由方向核沿直线的总变差一致有界。
* 在 $l=-1,0$ 两行，除上述四个角位以外，先在每个涉及的真实行上作横向单位差分。只剩两个端列，每列至多 $k+1$ 项，除以 $n$。按横指标的奇偶分开，单项和沿子行的总变差都是 $O(1/k)$，仍由逐条直线上的核变差得到。墙上归零和加倍只作常数系数线性组合。$i=-1,0$ 两列对称。角位的剩余误差已为 $O(1/k)$。
* 按奇偶分开的横、纵步相位增量分别为 $2z_k$ 与 $2/N_0-2z_k$，与有界型无理数 $2z,-2z$ 相差 $O(k^{-2})$。每个长度 $O(k)$ 的子串对任意弧都有 $O(\log k)$ 的计数差异。确实每个连分数分母长的块与均匀网比较有 $O(1)$ 误差，分解到这些块需 $O(\log k)$ 项。步长误差只需将弧两端各扩缩 $O(1/k)$。分部求和，普通行共 $O(k)$ 行，墙带只有固定条数，即得所述估计。

余项总和实际为零，因为混合差分总和和 (6) 主项总和都是零。由 $D$ 的零均值，沿指标圆累加后得到
$$
      \frac{D_m}{c_1}=2z-
                \#\{j\in\mathbb Z: |2t_m-j|<z\}
                                   +O(k^{-1}\log k)
$$
在所要求的内部位置成立。合并第一、末项以及把两个跳变换成对称端点时，零均值调整为 $O(1/N_0)$。把 $z_k$ 换为 $z$ 也不改变内部位置的断点侧别。事实上 $2t_m$ 离 $0,\pm z$ 模一至少为常数倍 $1/k$，因为 $H$ 是 $k$ 的倍数，靠近这些断点会靠近物理横墙。上式的主项为 $f(2t_m+z)-f(2t_m-z)$，即得 (1)。

## 4. 控制累积的线性项

对 $p_m=O(1)$ 及 $|j|\le\sqrt k$，位置 $m+jH$ 在模一物理方形上的横距变化为 $O(k^{-1/2})$，竖坐标不变，仍远离墙。用 (1) 迭代并令
$$
             \epsilon_m=p_{m+H}-p_m-g(t_m),
$$
有
$$
       p_{m+jH}-p_m
         = j\epsilon_m+\sum_{i=0}^{j-1}g(t_m+i z/2)
                                     +O(j^2\eta_k^2).               \tag{7}
$$
每步相位用 $z$ 代替 $z_k$ 只改动 $O(|j|/k^2)$，由墙回避不跨断点，分数部组合在每段的斜率为四。

取 $z$ 的一个连分数分母 $Q$，使 $Q\asymp\eta_k^{-1}$ 且 $Q\le\eta_k^{-1}$。这由有界型保证。在 $j=\pm Q$ 时 (7) 中的总和是 $O(1)$，因为 $g(t)$ 是 $2t$ 的均值零有界变差函数，每个分母块对弧的计数差仅为 $O(1)$。两边都用 $p_{m+jH}\ge0$，得 $\epsilon_m=O(\eta_k)$。这就证明 (2)。若使用所有长度的 $O(\log k)$ 差异度而不选分母，这里会多出一个对数因子。

最后在内部沿原指标有 $\Psi_{m+r}-\Psi_m=O(|r|/k)$，可由 (4) 的两次端层消去。取 $r=\pm\lfloor\sqrt k\rfloor$，用 $P_{m+r}\ge\min P$，得到 $\Psi_m=O(k^{-1/2})$，从而 (3) 成立。$\square$

同样的选分母方法也适用于 [PhaseCodes (7)](https://github.com/RunxuanMa/dyadic-separation/blob/a800eaa/papers/paths/PhaseCodes.md) 的两格步长。在该文 (8) 的下界下，用 $2z$ 的分母 $Q\asymp\sqrt{k/\log k}$ 取两符号，就得到 $|w_m|=O(\sqrt{\log k/k})$。从而该文的有界返回代价比较可用到常数倍 $\sqrt{k/\log k}$ 步。

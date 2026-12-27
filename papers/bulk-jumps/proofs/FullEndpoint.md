# 正错配整网的最大间距与固定孔急降的同一常数

取 $\alpha=\sqrt3/2$，整数 $m,k\to\infty$，并令
$$
  0<c_0\le mg\le C_0,\qquad g=m-\alpha k,\qquad
  N=\left\lceil(2m+1)(k+1)/2\right\rceil .
$$
$T_N$ 表示单位方形中 $N$ 点的最大可行最小间距。用 [TableThreshold](TableThreshold.md) 所定义的实数表容量 $D$，记 $E_*=D(\sqrt3)$。

**定理 1**　上述整网点数的真正端点满足
$$
 \boxed{\quad
    E_N^{\rm end}:=\frac{2(m-1/T_N)}{g^2}\longrightarrow E_*,
       \qquad E_N^{\rm end}\le E_*+O(m^{-1/5}).
       \quad}                                                     \tag{1}
$$
上界的余项只有一侧。由 [TableRecursion](TableRecursion.md)，
$$
              1.2913021019141568998<E_*\le1.2958203125 .
$$
特别地当 $m^2-3q^2=1,\ k=2q$ 时，
$$
       N=2mq+m+q+1,\qquad m^4(T_N-1/m)\longrightarrow E_*/8 .     \tag{2}
$$
这是所有构型的可行端点。没有预设最密构型的接触图、相位或对称性，也没有主张有限 $N$ 的精确半径或唯一性。$T_N$ 本身不计入 $J(N)$。

## 1. 只需在有界压缩量上试验

对任意给定 $x<E_*$，取宽高比严格小于 $\sqrt3$ 且每排能量超过 $x$ 的一张固定表。由 [RowClocks 第 5 节](../../paths/RowClocks.md) 的提升，对两种奇偶性都有**不删标号的整网**，满足最小间距一、边长 $m-\sigma$、$2\sigma/g^2$ 趋于一个大于 $x$ 的常数。因此 $\liminf E_N^{\rm end}\ge E_*$。

反向先固定一个绝对常数 $C>\sqrt3$，只试验
$$
             \ell=m-\sigma,\quad 0\le E=2\sigma/g^2\le C
$$
的可行性。下节将证明每个这类 $N$ 点可行者都满足 $E\le E_*+O(m^{-1/5})$，所以 $E=C$ 不可行。按边长的单调性，更小边长也不可行。由 $E_*\le\sqrt3$，这就同时证明真正端点在试验范围内及 (1)。

注意这里 $\alpha N/\ell^2$ 可以大于一，不能直接把要求 $a\le1$ 的固定孔得分下界套给 $N$。下面不使用距离和最优性。

## 2. 每个整网可行者给一张表

有 $N=\ell^2/\alpha+(1+1/\sqrt3)\ell+O(1)$，$2\ell$ 及 $\ell/\alpha$ 的最近整数分别为 $2m,k$。[SurfaceMatching 定理第 2 项](../../square/SurfaceMatching.md) 在交换轴后给出完整匹配，最大物理误差 $o(1)$，总平方误差 $O(1)$。后一项也可从该文第 2–3 节看出，固定一次足够小的容差，局部有限重排只改变有界个配对，其余配对保留原平方和界。配对误差小于 $1/4$ 时唯一。用未缩放标号 $(i/2,\alpha j)$ 只多出逐点 $O(1/m)$。由 [NoBubbles 引理 1](NoBubbles.md)，每点实际坐标均可写为
$$
             (i/2,\alpha j)+g(U_{ij},V_{ij}),\qquad
                         |U_{ij}|+|V_{ij}|\le C' .
$$

引用 [VerticalWork 第 2 节](VerticalWork.md) 中只用分离和墙的部分。记 $s_j=\max_i |U_{ij}|$，$b_j=\operatorname{var}_j U$，$v_j=\operatorname{var}_j V$，变差沿标号排。该文 (4)、(6) 给
$$
        \sum_{j=0}^k(s_j+b_j)\le C',\qquad
                          \sum_{j=0}^k v_j\le C'm .               \tag{3}
$$
取 $\eta=m^{-3/5}$，$R=m^{2/5}$。排号只取横跨两竖墙标号的长排。删掉距任一端排小于 $2/\eta$ 的排，$b_j>\eta$ 或 $v_j>R$ 的排，及在某个含 $j$ 的整数区间上 $s$ 的平均值超过 $\eta$ 的排。共删 $O(m^{3/5})$ 排。对于最后一类，选各个坏区间中最长者，删除与它相交者，再重复。所选区间不交，其三倍加宽覆盖全部坏排，故由 (3) 得个数界。保留的长排数为
$$
                     r=m/\sqrt3+O(m^{3/5}).
$$
长排上按横坐标 $i/2=0,\ldots,m$ 编列。

每个保留排上的 $V$ 都在 $[-C'\eta,1+C'\eta]$ 中。为说明墙端的比较，设所考察标号距底 $D=j$ 排。取 $l\in[D/20,D/10]$ 使 $s_l\le C'/D$。从底排同一点先向左、向右各走 $l$ 个同号上行斜步，使两终点都能再由上行斜步到达所考察标号。可以把目标横标号夹到 $[l+2,2m-l-2]$ 并调到底排奇偶性来选起点，因为 $D\le k<2m$，$l\le D/10$。底排 $V\ge0$，由 VerticalWork (5) 对两个方向相加，至少一终点 $V\ge-C'(1/D+g)$，初始 $U$ 相消。再用该文 (7) 比较到目标，得下界。顶端用 $(\ell-\alpha k)/g-V$ 倒排同理得上界。

两个保留长排相隔 $d$ 个保留排步时，原标号至少相隔 $2d$。凡列号之差至多 $d$，用同一 (7) 及保留排的平均值条件即有
$$
                        V_{\rm 后}\ge V_{\rm 前}-C'\eta .         \tag{4}
$$
先把高度截到 $[0,1]$，再把每个高度换成它自己以及在此前各保留排、列距至多保留排步数的所有截断高度的最大值。由三角不等式，这是精确满足锥序的 $(m,r)$ 表；由 (4) 与两墙比较，总改动逐点至多 $C'\eta$，无须逐排累加。

最后沿一条保留长排将水平分离式
$$
                 2g\Delta U+g^2((\Delta U)^2+(\Delta V)^2)\ge0
$$
相加。左端 $U\ge0$，右端 $U\le-\sigma/g$，所以 $\sum(\Delta V)^2\ge E-b_j^2$。将各个 $V$ 改动至多 $C'\eta$ 使平方差和减少至多 $4C'\eta v_j$，用 $(u+v)^2\ge u^2-2|u v|$。于是表的每排能量至少
$$
                       E-O(\eta^2+\eta R)=E-O(m^{-1/5}) .
$$
由 [TableThreshold 定理 1](TableThreshold.md) 允许非严格比值和局部 $1/2$-Hölder 界，
$$
                E\le D(m/r)+O(m^{-1/5})
                        \le E_*+O(m^{-1/5}) .
$$
这就完成上界。由 $mg\to1/2$ 和 $T_N-1/m=\sigma/(m(m-\sigma))$ 即得 (2)。

**和带孔结论的关系。** 同一个 $E_*$ 在固定正孔的 [TableThreshold 定理 3](TableThreshold.md) 中给出整带点数离开低亏损的分界，那里须先留出临界误差，再选孔大小。本篇只在完整标号数 $N$ 上把它识别为真正的可行边界修正项。两者不能通过把有孔最优者直接补满来相互推出。

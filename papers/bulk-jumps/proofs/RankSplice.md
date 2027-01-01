# 斜格带的两条阶梯接缝

在 [RankPaths](RankPaths.md) 的横穿路上，费用的时间平均有下界，最便宜的一条路仍可能不花钱。[RankPulse](RankPulse.md) 说明不能只保持所有切向投影不变。这里把带内的**切向投影本身换成时间平均**。对每两个相邻格号，上下各有两种可选接法，三向不等式保证至少能选一种。不用数转折，也不用假设没有反序。

## 1. 有限格上的接缝

在三角网的整数坐标 $(i,j)$ 上写 $q=p-d$，要求
$$
  p_i(j+1)\ge p_i(j),\qquad d_{i+1}(j)\ge d_i(j),\qquad
                         q_i(j+1)\ge q_{i+1}(j).                  \tag{1}
$$
依次称为 $T,H,V$。格号为 $0,\ldots,L+1$，时间至少覆盖 $a-L-2\le j\le b+L+2$，$a\le b$。原值满足 (1)。在 $1\le i\le L$ 给常数 $p_i^*,d_i^*,q_i^*=p_i^*-d_i^*$，满足
$$
 \begin{gathered}
       d_i^*\le d_{i+1}^*,\qquad q_i^*\ge q_{i+1}^*
                              \quad(1\le i<L),\\
       p_i(a)\le p_i^*\le p_i(b),\\
       d_0(j)\le d_1^*,\quad q_0(j)\ge q_1^*,\quad
       d_{L+1}(j)\ge d_L^*,\quad q_{L+1}(j)\le q_L^* .            \tag{2}
 \end{gathered}
$$
最后一行在上述时间带内要求。

**接缝引理。** 可以只在 $1\le i\le L,\ a-L\le j\le b+L$ 内改值，把 $a\le j\le b$ 全换成星号值，其他位置取同格号的星号值或原值，保持所有 (1)。原网在所给范围之外不需变化。

**证明。** 格号 $i$ 的最后一个下侧原值时刻记 $l_i$，第一个上侧原值时刻记 $u_i$。取 $l_1=a-1,\ u_1=b+L+1$，每前进一个格号，两者各自不动或减一。在 $l_i<j<u_i$ 取星号值。这样 $l_i<a,\ u_i>b$，两条 $T$ 接缝由 (2) 保证。核对跨格号的边。

* 在下侧，若 $l_{i+1}=l_i=l$，唯一新旧相接的边是 $V$，需 $q_{i+1}(l)\le q_i^*$。若 $l_{i+1}=l_i-1$，只有 $H$，需 $d_i(l)\le d_{i+1}^*$。若都不成立，原来的 $H$ 给
$$
             p_{i+1}(l)>q_i^*+d_{i+1}^*\ge p_{i+1}^* ,
$$
与 $T$ 和 $l<a$ 矛盾。
* 在上侧，若 $u_{i+1}=u_i=u$，只需 $q_i(u)\ge q_{i+1}^*$。若 $u_{i+1}=u_i-1$，只需 $d_{i+1}(u-1)\ge d_i^*$。若都不成立，原来的 $V$ 给
$$
           p_{i+1}(u-1)<q_{i+1}^*+d_i^*\le p_{i+1}^* ,
$$
与 $T$ 和 $u-1\ge b$ 矛盾。

两侧可独立递推。未列出的边或两端同类，或跨出左右边界，均由 (1)–(2) 满足。$\square$

## 2. 要留下多少横穿余量

令 $\bar p_i,\bar d_i,\bar q_i$ 为 $[a,b]$ 上的平均，$J=b-a+1$，$|p|,|d|,|q|\le B$。置
$$
 V_i^+=\sum_{k=1}^i(\bar p_k-\bar p_{k-1})_+,\qquad
             S_i=\bar d_i-\bar d_0-V_i^+ .                       \tag{3}
$$
对每个格号都定义
$$
       p_i^*=\bar p_i,\quad d_i^*=\bar d_0+\epsilon+V_i^+,\qquad
                     q_i^*=p_i^*-d_i^*.                           \tag{4}
$$
两端只为比较，并不改值。$d_i^*$ 非减，$q_i^*$ 非增。若两个端格号 $i=0,L+1$ 在整个带中都有
$$
       |d_i(j)-\bar d_i|,\ |q_i(j)-\bar q_i|\le\epsilon,\qquad
                              S_{L+1}\ge2\epsilon ,
$$
则 (2) 成立。事实上 $d_0^*=\bar d_0+\epsilon,\ q_0^*=\bar q_0-\epsilon$，右端有 $d_{L+1}^*\le\bar d_{L+1}-\epsilon,\ q_{L+1}^*\ge\bar q_{L+1}+\epsilon$。由 $H,V$ 的平均，后者错一项至多 $2B/J$，有
$$
        S_i\ge-2Bi/J,\qquad
        \bar d_i-d_i^*=S_i-\epsilon .                            \tag{5}
$$
故高宽比大时，内段各格号的平均 $d$ 至多小量增加，在任何有固定正 $S_i$ 的格号上均可实降。星号值只用 $B,\epsilon$ 和 $L/J$ 即可控制。上下过渡共至多 $2L^2$ 个点，原值的时间振幅不必小。

在 (1) 仅精确到 $-\eta$ 的原构型上，仍有 $S_i\ge-i(2B/J+\eta)$。更精确地，写
$$
 S_i=\sum_{k=1}^i\min\{\bar d_k-\bar d_{k-1},
                                      \bar q_{k-1}-\bar q_k\}.      \tag{6}
$$
可以在选定的有限个 $k$ 上保留两平均差的较小值，余下才用上述负误差。这个估计不需对原构型应用接缝。实际应用在 [NoStraight](NoStraight.md) 中先传递 (6) 的收益，再在三向投影**精确**的比较网上接缝。

# 参数 47 删一点的跳幅由三个一维最小值决定

[LostLeading](LostLeading.md) 已证明下文的二阶差为 $O(\sqrt{\log k/k})$，并保留同阶的公式误差。

用 [SignedLinks](SignedLinks.md) 的 $(-1,4)$ 轨道，取原点数四峰全局真跳的精确间距 $t_4$。仍只在少一点的单空位匹配类上计算，记闭值、严格右迹为 $F^{\rm mat}(t_4),F^{\rm mat}(t_4+)$。以下判据不需要先有这两个值的极限跳幅。

## 1. 三个数

令
$$
 \begin{gathered}
      z_k=Z/N,\quad a_k=(1-z_k)/4,\quad c_k=z_k-a_k,\quad
      \delta_k=7z_k/2-1,\quad
      u(m)=(m+1/2)/N-a_k,\quad P_{\min}=\min_m P_m,\\
 c_1=(1-1/\sqrt3)(\sqrt2-1+\log(1+\sqrt2)),\qquad
             p_m=(P_m-P_{\min})/c_1 ,\\
      W_j=\min_{0<u(m)\le\delta_k/2}\big(p_m-j u(m)\big),\qquad
      \Lambda_k=2W_4-W_0-W_8 .
 \end{gathered}                                                     \tag{1}
$$
$P_m$ 是 [FourOrbits §2](../../paths/FourOrbits.md) 的整网离散得分原函数，含墙切向项。$W_j$ 和 $\Lambda_k$ 均随有限网格变化。计算 (1) 只需一次沿指标圆的累积和。给 $P_m$ 的全部值加同一常数不改变结果。

**定理 1**　在每个充分大的网格上 $\Lambda_k\ge0$，并有
$$
 \begin{split}
     k\big[F^{\rm mat}(t_4)-F^{\rm mat}(t_4+)\big]
                 &=\frac{47 K c_1}{32}\Lambda_k+o(1),\\
      \limsup \Lambda_k&\le4\tau,\qquad
                         \tau=12z-7/2=.0060555253\ldots .
 \end{split}                                                       \tag{2}
$$
因此沿任意 $\liminf\Lambda_k>0$ 的子列，原点数的真跳传到少一点的匹配类。若 $\Lambda_k\to0$，则该类在这里的跳幅为 $o(1/k)$，允许仍有更小的跳跃。若全平面单缺口性质成立，(2) 适用于真实全局值。证明在第 5 节给出闭值与右迹各自的精细式。

## 2. 有界平移费用

这里的 $z=(12+\sqrt3)/47$ 无须落在 [EvenReturns](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/papers/paths/EvenReturns.md) 的普通带中。用到的是该文第 3 节的水平平移计算，它从 FourOrbits 第 4 节直接得到。置
$$
 f(t)=\{t\}-1/2,\qquad
         v(t)=f(2t)+2f(2t+z)+f(2t+2z).
$$
对任一满足 $p_m=O(1)$ 的序列，任取固定整数 $h$，有
$$
      p_{m+hZ}-p_m
              =\sum_{i=0}^{h-1}v((m+1/2)/N+iz)+o(1),              \tag{3}
$$
负 $h$ 时为反向和。此处及下文允许在 $m+hZ$ 后再沿正斜步移有界步，代价为 $o(1)$。

事实上 $P_{\min}/\ell\to-P_*$，故 $\pi(m)$ 趋于 $\Phi$ 极小点集，远离墙。后一句沿正斜步的结论由 [InfiniteJumps §2.1](../../square/InfiniteJumps.md) 得到。FourOrbits (6) 给出 $p$ 的水平二阶差分等于 $v(t)-v(t-z)+o(1)$，$t=(m+1/2)/N$。距任何固定分界指标 $N(l+2h'z_k)/4$ 至少为常数倍 $k$，因为 $Z/2$ 是 $k$ 的倍数模 $M$ 为一，$N/4$ 是 $M,k$ 之一的倍数。若距此类指标为 $o(k)$，至少一个物理坐标趋墙。故所有分界取实际一侧，$z_k$ 换成 $z$ 无碍。于是 (3) 至多缺一个线性项 $h w_m$。从 $p_{m+hZ}\ge0$ 及 $p_m=O(1)$，对 $h=\pm H$ 先固定 $H$，再令 $H\to\infty$，无理转动上 $v$ 的均值为零且区间差异度趋零，得到 $w_m=o(1)$。这证明了 (3)。

从 $P_{\min}$ 的一个位置出发，有界多个水平步就能命中 $0<u<\delta_k/2$ 的固定内部区间。故所有固定 $j$ 的 $W_j$ 均有界，极小者都满足 $p_m=O(1)$。这些极小者离 $u=0$ 至少为常数倍 $1/k$，因为该端点与空位指标只差 $O(1)$ 步，物理极限不可能是方心。离 $\delta_k/2$ 也有同样的距离，因为 $a_k+\delta_k/2=(6z_k-1)/4$ 是前述墙分界。

设 $t=(m+1/2)/N=a_k+u$，$0\le u\le\delta_k$，$p_m=O(1)$。有
$$
 \begin{split}
       p_{m-Z} &=p_m+C_*-8u+o(1),\qquad C_*=-v(a-z),\\
       p_{m^\dagger} &=p_m+12(\delta_k-2u)+o(1),\\
       m^\dagger&=3Z-N/2-1-m,\qquad u(m^\dagger)=\delta_k-u .
 \end{split}                                                       \tag{4}
$$
第二式用 $P_{-1-m}=P_m=P_{m+N/2}$，所以 $P_{m^\dagger}=P_{m-3Z}$。其余是把 (3) 中一、三步的仿射项相加。写 $\delta_*=7z/2-1$。对 $0\le v_1\le\delta_*/2-\tau$ 还有
$$
             \sum_{i=0}^{11}v(a+v_1+iz)=C_{12}+96v_1,\qquad
                   C_{12}=.2785541654\ldots>12\tau .              \tag{5}
$$
这些恒等式在区间内无分数部分的断点。

于是对 $j=0,4,8,12$，$W_j$ 的任意极小者都满足
$$
                               u(m)\le\tau+o(1).                   \tag{6}
$$
若极限大于 $\tau$，将 $m$ 平移 $-12Z$ 后用半周期选择代表，$u$ 减少 $12z_k-7/2$，仍在 (1) 的范围内。由 (5)，$p_m$ 的下降超过线性项的变化，矛盾。另由 (4)，在较大区间 $0<u<\delta_k$ 上，对于 $p_m=O(1)$ 仍有
$$
                         p_m-j u\ge W_j-o(1)\qquad(0\le j\le12).
                                                                    \tag{7}
$$
确实当 $u>\delta_k/2$ 时反射会使左端变化 $(12-j)(\delta_k-2u)+o(1)$。

## 3. 有限位置的代价

令
$$
 \begin{split}
 B_k&=R_0-\frac{nBA}{4\ell}\left(8P_{\min}-
                                  \sum_{q\in\mathcal S}P_{C_q}\right),\\
 C_k&=\frac{2 k nBA c_1}{4\ell}\ \longrightarrow\
                                         \frac{47 K c_1}{32}.
 \end{split}
$$
$B$ 是格尺度，$B_k$ 是分数基准。四个 $C_q$ 取任意相邻负步。由原函数的一致极限有 $B_k=R_0+G+o(1)$。

取 $k(B_k-S(Y))$ 有上界的匹配序列。SignedFour 的上界使之达到 $R_0+G+o(1)$，故 SignedLinks 适用。其 (3) 给出
$$
           k(B_k-S(Y))\ge C_k (p_{m_x}+p_{m_y}
                                +p_{m_{Y_0}}+p_{m_X})+o(1).       \tag{8}
$$
故这四个 $p$ 均有界。以下将每个正位置的相位统一改成 $a_k$ 加一个参数。取指标
$$
 i_1=m_y,\qquad i_2=N/2-1-m_{Y_0},\qquad
 j_1=Z-1-m_x,\qquad j_2=Z-N/2+m_X .
$$
令 $u_l=u(i_l),\ w_l=u(j_l)$，$l=1,2$。用半周期及反射，
$$
     p_{m_y}+p_{m_{Y_0}}=p_{i_1}+p_{i_2},\qquad
     p_{m_x}+p_{m_X}=p_{j_1-Z}+p_{j_2-Z}.
$$
从后两个有界项用 (3) 正移一步，$p_{j_1},p_{j_2}$ 也有界。SignedLinks (1) 的三个有限间隔**精确**变为
$$
      d_l=N(w_l-u_l)-1\ (l=1,2),\qquad
                       d_0=N(\delta_k-w_1-w_2)-1 .                \tag{9}
$$
又 $u_l\gg1/k$。所以四个参数都严格在 $(0,\delta_k)$ 内，距两端至少为常数倍 $1/k$。用 (4) 把 (8) 括号内的代价写为
$$
            2C_*+\sum_{l=1,2}\big(p_{i_l}+p_{j_l}-8w_l\big)+o(1).
                                                                    \tag{10}
$$

**闭值的代价下界。** 由 (7)，(10) 至少为
$$
                       L_k=2C_*+2W_0+2W_8
$$
减去 $o(1)$。

**严格者的代价下界。** 由 SignedLinks (2)，三个 $d$ 至少一个有界。若 $d_1$ 或 $d_2$ 有界，对应的 $i_l,j_l$ 相差有界步，故该对括号内的代价至少为 $2W_4-o(1)$。于是 (10) 至少为 $L_k+\Lambda_k-o(1)$。若 $d_0$ 有界，$j_2$ 和 $j_1^\dagger$ 相差有界步。设 $w_1\le w_2$，否则交换下标。由 (4)、(7)
$$
  p_{j_1}+p_{j_2}-8(w_1+w_2)=
       2(p_{j_1}-12w_1)+4\delta_k+o(1)\ge2W_{12}+4\delta_k-o(1).
$$
故超过 $L_k$ 的部分至少 $2(W_{12}-W_8)+4\delta_k-o(1)$。由 (6)
$$
  2(W_{12}-W_8)+4\delta_k\ \ge\ 4\delta_*-8\tau-o(1)
                                  >4\tau+.017-o(1).
$$
另一方面 $W_j$ 是最小仿射函数，关于 $j$ 凹，且
$$
         0\le\Lambda_k\le W_4-W_8\le4\tau+o(1).                    \tag{11}
$$
第二个不等式用 $W_4\le W_0$，最后一个用 $W_8$ 的极小者。因此第三种有界间隔代价严格较高。

## 4. 两种下界都在有限格上实现到 $o(1)$

各取 $W_0,W_4,W_8$ 的一个极小者 $M_0,M_4,M_8$。由最小值的两个比较相加，有
$$
                0<u(M_0)\le u(M_4)\le u(M_8)\le\tau+o(1).
$$
这些开区间中的指标到 $u=0$ 的格步数都至少为常数倍 $k$。而 $\delta_*-2\tau>0$，故下述选择的 $d_0$ 都有正的相位余量。

先在两对中都取 $i_l=M_0,\ j_l=M_8+10$。反求第 3 节的四个正步，按 $m\mapsto-1-m$ 反射成八步，另取四个碰空位的反射对称负步。此时 $d_1,d_2\ge9$，所有正负步的相位顺序和 SignedSimplex (6) 表一致。具体地，有限短窗的进出事件用 $T$，长窗用 $Z$。两种事件表中，可能不具有发散格步间隔的只有 $x+y$ 或 $1-X-Y$ 与窗长的比较，(9) 的两处余量均足够。实际空位的负步相位与标称值差 $O(1/N)$，相关余量均远大于这个误差。故长短窗计数只取一、二，按 SignedFour 引理 3 的接触检查得到闭可行者。其得分在 (8) 取等到 $o(1)$，因为步重恰为 $\pm A$，墙法向为零，辅助点的精细删除等式见 [FourTransfer (5)](FourTransfer.md)。增加十个格步的代价为 $o(1)$。所得 (10) 是 $L_k+o(1)$。

再把第一对换成 $i_1=M_4,\ j_1=M_4+1$，其余不变。此时 $d_1=0$，$m=-1-m_x$ 与 $m+T=m_y$ 构成一对，来自 $w_1=u_1$ 的面。短窗的正步进入与正步离开同时发生，其反射也一样。表中在 $m$ 之前的低段长度以格步计趋于无穷。在 $m-T$ 之前，低段也有发散的格步长度。具体地，前者在 $a-z$ 与 $y-z$ 两个切口之间，长为 $Nu_1+O(1)$ 步，后者对应交换下标并平移半周后的第一、二行间隔。故 SignedFour (5) 对每个固定长度成立。负步进入仍独立。$Y'_i\ge0$，由 SignedFour 引理 3 得到严格右迹下界。可让严格增距运动的得分变化为 $o(1/k)$，因为在每个固定格上运动可任意小。这时 (10) 是 $L_k+\Lambda_k+o(1)$。

## 5. 结论和检验

对闭最优者及距严格上确界 $o(1/k)$ 的严格竞争者，上节确保 $k(B_k-S(Y))$ 有上界，因此第 3 节的比较覆盖全部所需序列。合起来给出
$$
   \begin{split}
       k(B_k-F^{\rm mat}(t_4))&=C_k L_k+o(1),\\
       k(B_k-F^{\rm mat}(t_4+))&=C_k(L_k+\Lambda_k)+o(1).
   \end{split}                                                     \tag{12}
$$
相减即 (2)。全平面条件下的归约用 SignedFour 推论 5 的同一证明，闭值与右迹两列分别取精度 $o(1/k)$。$\square$

[three_minima.py](../certificates/three_minima.py) 验证 (4)、(5)、(11) 用到的仿射关系及严格常数。计算 (1) 的实际格点最小值需要带墙项的 $P_m$。将其直接替换为 $\ell\Phi(\pi(m))$ 一般只知误差 $o(k)$，不足以代入 (2)。

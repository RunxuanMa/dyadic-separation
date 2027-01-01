# 外侧完整带只抽查固定数目的长排

> 暂停时保存的推导草稿，尚待独立审查。文中结论暂不作为已证输入。

这里用 [DetourAiry](DetourAiry.md) 和 [SampledSlants](SampledSlants.md) 将外侧完整带的横步费用再缩小一个网格因子。若其他费用不足，必须有一整段正比例排，其中**每一条长排**都有实际未接触的横步在快速张开。该段可随速度改变。

## 1. 只取每个区块中指定的一排

使用 [FastLong §1](../proofs/FastLong.md) 各自的窗口、网格、轴序和起始段。先按 [DetourAiry (2)](DetourAiry.md) 固定孔带、$A,d_0$，再选 $\gamma>0$ 足够小及相应 $z>0$、匹配精度。固定正数 $0<c_0\le mg\le C_0$ 为上下界。$|w|>d_0$ 为上下两块远带，均在完整匹配内，$a_i\ge3\gamma$。用标号 $w=(j-k/2)/(2m)$，不随得分改变。写 $\mathcal F$ 为两远带长排的所有横步。下文常数允许依赖这些固定选择，与所取速度、排和网格大小无关。

**定理 1。** 有 $\delta>0$ 及 $c,C,R_*>0$。在所有充分大网格、每个相对窗起点右迹损失不超过 $z$ 的闭值全局最优者，取任一批远带长排使各排至下一被读长排的最近排号距离在 [SampledSlants §2](SampledSlants.md) 意义下至多 $\delta m$。则有一组行 $\mathcal L$，对所有速度同时成立
$$
 \begin{aligned}
     &\sum_{\mathcal L}w_e s_e\le Cm,\qquad
          W(v)+cN'(v)\le C\sum_{\mathcal L}w_e (L_e(v))_+ .         \tag{1}
 \end{aligned}
$$
点对行长度至多 $R_*$，在两端 $a_i\ge3\gamma$ 只用斜步和 $|w|\le d_0$ 的长排横步，以及**被读到的**远带长排横步。墙隙只用参考墙标记。$N'$ 同 SampledSlants 第 2 节。

**证明。** 逐项按 [NoLongCost §§2–3](../proofs/NoLongCost.md) 接合内外两种压力。由 DetourAiry 可取 $\gamma$ 小到过渡带处改动为零，外部系数在此等于 $h_0$ 按长排两倍给权，含 [DetourAiry (1)](DetourAiry.md) 的 $o(1)$ 势误差。短排横步在过渡的外部公式中也不必出现。内图控制 $A_{c,0}$，并在 $\theta<1/2$ 的交叠区控制 $A'$ 的相应部分。$\theta\ge1/2$ 时外图系数下界控制 $A'$，所有墙标记也有下界。外图费用用近接触行的总费用，系数有固定上界。记
$$
          M_* = A_{c,0}+A'+B_w+\sum_{u_i\le3f_i}|v_i|,
$$
$P$ 为两图和内侧变带宽短弦的正部和。使用 SampledSlants (2) 末式及 (3)，有
$$
  \begin{split}
    N'&\le C(M_*+P)+C\lambda_M N',\\
    W(v)&\le CP-c M_*+
       \left(\varepsilon+C/L+C/T+C\lambda_M+o(1)\right)N' .
  \end{split}
$$
这里 $L,T$ 为 [AdaptiveBand 引理 3](../proofs/AdaptiveBand.md) 的常数，$\varepsilon$ 是内图误差。第一式只需同 NoLongCost 的内截断，不会在远带用到未读的横边。$C$ 不依赖 $M,\delta$。取内图误差和 $1/L,1/T$ 充分小，再取 $\delta$ 小，最后取 $m$ 充分大，$\lambda_M\le\sqrt{\delta+1/m}$，可吸收以上误差。如此得到 (1)。$\square$

把每一远带均分成固定数目的连续排块，取整误差不超过两排。固定分块可使每块排号跨度不超过 $\delta m/3$，长排数至少 $\delta' m$，其中 $\delta'>0$ 固定。每块只取**任意一条**长排，即满足定理 1。用 $\mathfrak B$ 表示这些块，$K=|\mathfrak B|=O(1)$。

## 2. 物理运动与两次门槛

写
$$
   P_e(H)=(w_e/m)(s_e'-H s_e)_+,\qquad
   b_j(H)=\sum_{e\in\mathcal F\text{ 在排 }j}P_e(H) .
$$
单独取 $P_0(H)$ 等于下述各项之和。

* 所有参考标记的墙隙、两端 $a_i\ge3\gamma$ 的全部斜步、同区中 $|w|\le d_0$ 的长排横步，按 $P_e(H)$ 读数。
* 在 $d_{il}\le R_*,\ \min(a_i,a_l)<3\gamma$ 中，取满足 $\sum w_e s_e\le Cm$ 的任意点对子集上 $P_e(H)$ 最大和，用 (1) 的常数。

因此 $P_0$ 不含远带的任何横步。对任一正则最优支及 $H,L_2\ge0$，
$$
 \boxed{\begin{aligned}
 Z&\le C\left[\frac1m+H+P_0(H)+
                   \sum_{B\in\mathfrak B}\min_{j\in B} b_j(0)\right],\\
 Z&\le C\left[\frac1m+H+P_0(H)+
                  \frac{L_2}{m^2}+\frac1m\sum_{e\in\mathcal F}P_e(L_2)\right].
 \end{aligned}}                                                   \tag{2}
$$
极小只取该块的长排。第一式逐块按 $b_j(0)$ 最小取样，其他行用 (1) 的当前费用扣 $Hs_e$。实际改箱用 [SparseOpenings §3](../proofs/SparseOpenings.md)。第二式先以每块平均代替最小值，再用 [FastLong (3)](../proofs/FastLong.md)
$$
      \frac1m\sum_{e\in\mathcal F}(w_e/m)s_e
                                       \le C/m^2 .               \tag{3}
$$
不能先把 $L_2s_e$ 从每块最小项中扣去后直接使用 (3)，因为一排的间隙总量可能大于块平均。

**推论 2。** 固定 $\epsilon>0$ 充分小，$0<\nu<\xi$。在 $Z\ge m^\nu$ 的正则起始层，对每一最优支至少有一项成立。

1. $P_0(\epsilon Z)\ge c Z$。
2. 某块 $B$ 的**所有**长排各有 $b_j(0)\ge c Z$。其中至少一半还同时满足
$$
               \sum_{e\in\mathcal F\text{ 在排 }j}s_e\le C_1/m^2,
                   \qquad b_j(\epsilon m^2 Z)\ge c_1 Z .          \tag{4}
$$

**证明。** 若第一项不成立，(2) 首式给一块的最小值至少 $c'Z/K$。用 (3) 和块的长排数下界，得到至少半数的当前间隙界。$w_e/m\le C$，把 $\epsilon$ 从一开始取足够小，扣除时在这些排上至多损失最小下界的一半。$\square$

条件 2 特别要求该块每条长排都有**未接触横边**，即使允许两端不贴墙。如果各块都能找到一条横步全接触的长排，即使没有正的贯通荷载，也只可能是条件 1。一般地，只要各块都能找到一条 $b_j(0)=o(Z)$ 的长排，同样如此。这里 $\epsilon m^2 Z$ 是**相对**速度的门槛，不是单位间距的导数。

## 3. 九窗检验

用同组各窗自身的 $m,Z$。以 $H=\epsilon Z$，$L_2=\epsilon m^2 Z$ 代入 (2)，吸收相对项，以 $\mathcal G_a,H_{a,z}$ 记 NoLongCost (6) 的正则起始段与开窗内部跳过层长，有
$$
 \boxed{\begin{aligned}
   9z-\sum_{a=1}^9H_{a,z}
   \le C\sum_{a=1}^9\int_{\mathcal G_a}
        \left(P_0(\epsilon Z)+
        \frac1m\sum_{e\in\mathcal F}P_e(\epsilon m^2 Z)\right)dE
           +O(n^{-(1+\xi)/2}) .
 \end{aligned}}                                                   \tag{5}
$$
亦可把远带项换成每块 $b_j(0)$ 最小值之和。用 $H=m^\nu,L_2=m^{2+\nu}$ 则误差为 $O(n^{-(\xi-\nu)/2})$。没有在起点和终点计算跳幅。无跳时，舍去长度 $O(n^{-(\xi-\nu)/2})$ 的共同低速层后，推论 2 在每个窗分别适用，块可互不相同。

**反向检验。** 若九窗全连续且 $P_0(\epsilon Z)$ 积分和不超过足够小的固定倍 $z$，则
$$
         \sum_{a=1}^9\int_{\mathcal G_a}\sum_{e\in\mathcal F}
                                  (s_e')_+\,dE\ge c z\sqrt n .
$$
如在 FastLong (7) 中以 $K_1$ 计固定标号及固定远带的正则段数，由 (3) 的未平均版，
$$
    \sum_{a=1}^9\int_{\mathcal G_a}\sum_{e\in\mathcal F}(-s_e')_+\,dE
                         \ge c z\sqrt n-C K_1/\sqrt n .           \tag{6}
$$
即若缺少可比的关闭量，则 $K_1\ge c' z n$。这是 (1) 对真实连续损失的新限制，不能解释成至少这个数目的真跳或折点。每条间隙的导数可反复变号，标号及支也可能更换。尚须排除含有整块同时快速开隙的实际运动，或限制 $P_0$ 的总贡献。

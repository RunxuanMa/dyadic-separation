# 孔边的一小段观测消去交替运动

[ShortObservations §4](ShortObservations.md) 排除了简单交换长、短排。这里用有孔情形本来就要付费的一个小区间，取得反向估计。下文只处理固定余量，不宣称常数在该余量趋零时都保持有界。

## 1. 完整带

在 ShortObservations §1 的矩形中，只读斜步、长排横步和原文的墙标记，外加某一条短排上至少 $\eta m$ 条**连续**横步，$\eta>0$ 固定。该排可以是任意短排。在读取的长排中允许删去任意 $k_*$ 条长排的全部横步，令 $\rho=k_*/m$。这些长排及其邻排组成 $\mathcal D$，其余的读数绝对和（包括全部斜步、标记及指定短段）记为 $A_0^\circ$。

**引理 1。** 若 $\rho$ 充分小且 $m$ 充分大，则
$$
 \max_j\sum_{i\text{ 在排 }j}|v_i|+
       \left(\sum_{i\text{ 不在 }\mathcal D}|v_i|^2\right)^{1/2}
                                       \le C_\eta A_0^\circ .      \tag{1}
$$
常数也可依赖完整带的长宽比界。底排长时甚至无需该短段。

**证明。** 若首项无一致界，取 $\rho\to0,m\to\infty$ 的反例。按 ShortObservations (2) 墙面清零及反射，归一到 $\sum|a_p|=2m,\ A_0^\circ=o(m)$。读到的长排两端都有 $u=0$。故对 $1\le j\le c' m$ 中原有的**全部长排**有
$$
                 \sum_{j,p}|a_p+a_{p+j}|=o(m^2),
$$
其中 $c'$ 为正的小常数。被删的长排每排只用 $\sum_p|a_p|$ 付 $O(m)$。用该文 (3)–(4) 的步长二平均，不需符号函数项，得到分相位的强 $L^1$ 极限
$$
                    A_r(s)+A_{r+\epsilon}(s+t)=0
                   \quad(0<t<c',\ s\bmod 2)
$$
几乎处处成立。底排长时 $\epsilon=0$，由 $t\downarrow0$ 极限只能为零。底排短时 $\epsilon=1$，先有 $A_0=-A_1$，再由平移不变性得 $A_r=(-1)^r b$，$b$ 是常数。

此时指定短排编号 $j_*$ 是偶数。由强收敛以及 ShortObservations (2)，在该排原箱内有
$$
                 \sum_p|u(x_p,\alpha j_*)-(-1)^p b|=o(m),
              \qquad x_p=p+1/2+j_*/2 .
$$
整周期上对 $a_{p+j_*}$ 的误差不随所选偶平移改变。相邻差在指定短段的绝对和至少为 $2\eta m |b|-o(m)$，故 $b=0$，与归一矛盾。第二项用 ShortObservations §3 的斜线最大值及保留长排的 $|u|$ 最大值。短排的两端也各有两条到邻接长排的斜步。因此对 $\mathcal D$ 外的短排可从该长排传回平方和界。$\square$

## 2. 实际孔外的读数

用 [ShortExterior §1](ShortExterior.md) 及 [NoLongCost](NoLongCost.md) 的假设和符号。把 $\mathcal S$ 改成只留两族斜步和未删长排的横步，仍要求两端 $a\ge\gamma/4$，记作 $\mathcal S^\circ$。删去的长排均指上述 $k_*$ 条。相应地写 $A_\ell^\circ$ 表示这批行上的 $r_{ij}|D_{ij}|$ 总和，置
$$
 N^\circ=V+A_c+A_\ell^\circ+B_w,\qquad
 \omega=\sqrt\rho+m^{-1/4}.
$$

先在上下各取一条靠孔的短排。在单位箱，连续势差 $H=V_a-\tau_a$ 在竖直中线上向上下墙分别严格增加，由对称性在每条水平线上于中点取到最小值。取中点势差为 $.36\gamma$ 的两条水平线及最接近的短排。在中心附近各有长度至少 $\eta_\gamma m$ 的连续格段满足
$$
                           .33\gamma<a_i<.4\gamma ,               \tag{2}
$$
用势的一致 Lipschitz 界、[AdaptiveBand (2)](AdaptiveBand.md) 及该文证明中的一致势比较。各段所在整排到最近水平墙之间有完整标号且 $a_i>.32\gamma$。所用短段计入 $A_c$，还计入 NoLongCost (4) 的 $A_{c,0}$，因为 $\max f=o(m)$。因此没有在孔外新增任何短排横向读数。

**引理 2。** $\rho$ 充分小、$m$ 充分大时有
$$
 \begin{aligned}
 &\max_j\sum_{\substack{i\text{ 在排 }j\\a_i\ge\gamma/6}}|v_i|
    +\left(\sum_{\substack{i\text{ 不在 }\mathcal D\\a_i\ge\gamma/6}}
                                |v_i|^2\right)^{1/2}
                                      \le C_\gamma N^\circ/m,\\
 &\sum_{\mathcal S^\circ}|D_e-D_e^0|\le C_\gamma\omega^2 N^\circ/m,\\
 &\sum_{a_i\ge\gamma/3-O(1/m)}|v_i|\le
       C_\gamma(A_\ell^\circ+B_w+A_{c,0})+C_\gamma\omega^2 N^\circ .
 \end{aligned}                                                     \tag{3}
$$

**证明。** 前两式用 (1) 及 [TrimRows 引理 2](TrimRows.md) 的截断和分端点估计。取整个参考矩形及 (2) 的一个短段，截断在该段为一。第三式先对以上两个从墙直到短段的完整带分别使用 (1) 的逐排界和 (3) 第二式，得每排至多
$$
          C_\gamma(A_\ell^\circ+B_w+A_{c,0}+\omega^2N^\circ)/m .
$$
再沿 ShortExterior 引理 2 的两斜向处理离中心至少 $.08$ 的其余站点。在内盘先用长排，$\mathcal D$ 以外的这种排允许水平射线，另一条射线可取斜线。对短排则用两条斜步到同一相邻长排。此处只要长排未删就可用，故先对未删长排的所有需用站点作上面的估计，再对 $\mathcal D$ 以外的短排作传递。起点余量可用 $.31\gamma$。$\mathcal D$ 内总费用至多 $3 C_\gamma \rho N^\circ$。$\square$

## 3. 交换外部水平权

在 ShortExterior §2 的公式中改用下列系数。

* 斜步全部为一。短排和被删长排的横步为零，其他长排的横步为二，若在水平墙上则为一。
* 竖墙标记用所在长排的横步系数加一。在角点改为所在长排的横步系数加 $1/2$。
* 水平墙按斜步数乘 $\alpha$，一般为 $2\alpha$，长排真角点为 $\alpha$。

这些星包括墙角都精确平衡。因为未改斜步，长排水平权可以逐排独立取零或二。特别地，短排端点向左和向右的斜步数相同。在未删的内星，ShortExterior (5) 的交替号反向，仍由该文的两排配对消去。被删长排的全部一阶矩改动由 (3) 首项的逐排界给 $C_\gamma\rho N^\circ$。墙带一阶误差用 (3) 首项的平方和及逐排和，代价至多 $C_\gamma\omega N^\circ$。故对应 TrimRows (4) 有
$$
 \left|\sum_{\mathcal S^\circ}p_e D_e
      +\sum_w p_w(-\nu_w\cdot v_i)+\sum_i\psi(a_i)F_i\cdot v_i\right|
                     \le (C_\gamma\omega+o_\gamma(1))N^\circ .    \tag{4}
$$
没有沿错误方向直接套用短底排的无交替断言。

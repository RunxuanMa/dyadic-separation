# 切点两侧的斜向截力与起始横截线

在 [ReachArea](ReachArea.md) 的面积估计中，许可的接触步有时只让图高下降 $O(a/m)$。若用这个图高来量行程，会在体力项多付 $1/a$。改用另一个线性坐标 $x+y$ 后，行程只要净升高，这个坐标也有正的净增量，而每条未遇坏盘的步使它下降至少 $c/m$。

## 1. 两个斜向

沿用 ReachArea 的条件和单位方形长度。取六个切点之一，用当前连续孔的切点作原点，晶向切线作 $x$ 轴，外法向为 $y$ 轴。两轴都按欧氏长度计量。记局部图为 $y=f(x)$，$z=y-f(x)$。先取右侧，按 [TangentCuts §2](TangentCuts.md) 延伸到固定正长度的测力弧 $[t_1,t_2]$，其外法向离一条格向不到 $10^{-5}$，有
$$
            c x\le-f'(x)\le C x,\qquad |f'(x)|<.7,\qquad
                         f(0)=f'(0)=0 .
$$
只需在带固定缓冲的右侧图段上如此，左侧反射另取，可有不同的 $f$。

固定 $0<\zeta<1/10$，$N>0$，$0<c_1<C_1$，$C_2>0$。取
$$
       0<a\le m^{-\zeta},\qquad
       \frac{d}{ma}\le H\le c_2 a^2,\qquad
                           c_1 a\le v\le C_1 a .
$$
$c_2>0$ 固定充分小。取
$$
       c_i^*=(\kappa_i,1),\qquad
       \kappa_1=\epsilon_0 a,\quad\kappa_2=2\epsilon_0 a,\qquad
         p_i=y+\kappa_i x                                      \tag{1}
$$
其中 $\epsilon_0>0$ 固定充分小。星号和下标只用来区分向量与常数。令 $\mathcal A$ 为碰到下列窗的接触，要求它们在图管内，
$$
            |x-v|\le C_2 H/a,\qquad z\le H .
$$
这里不要求下界 $z\ge0$。实际点已满足 $z\ge-C\sqrt d/m$。

**定理 1**　对每个 $i=1,2$，每个避开站点的 $p_i$ 截线，均有
$$
   \boxed{\qquad
     \sum_{\substack{e\in\mathcal A\\ e\text{ 跨该线}}}
               l_e |c_i^*\cdot d_e|
            \le C_N\left[M\left(\frac{H^2}{a}+\frac d{ma}\right)
                                           +m^{-N}Y\right]=:P_H .
                   \qquad}                                       \tag{2}
$$
常数可依赖 $\zeta,c_1,C_1,C_2$ 和固定参数带。两方向的切向分量相差固定倍的 $a$，结论中没有除以这一个角差。$p_i$ 不是单位法向坐标，式中用的也是未归一化的向量。

## 2. 计入真实得分体力的可达集

对两种 $p_i$ 分别作以下操作。以窗的定宽格缓冲内的全部站点为种子，包含 $\mathcal A$ 的两端，种子都满足 $|x-v|\le 2 C_2 H/a,\ z\le2H$。在 $0<x<t_2$ 及图管内走任意有限条实际接触，要求 $p_i$ 不增。可先把图段右端稍作延伸。记
$$
                         F_i(x)=f(x)+\kappa_i x .
$$
种子处 $p_i\le-c_3 a^2$，因为 $-f(x)\ge c x^2/2$，先选 $c_2$ 小，再选 $\epsilon_0$ 小即可。故任何到达点都满足 $x\ge c_4 a$，用 $z\ge-C\sqrt d/m$、$-f(x)\le C x^2/2$ 及 $\sqrt d/m=o(a^2)$。常数 $c_3,c_4$ 可在减小 $\epsilon_0$ 时保持不变。于是
$$
               F_i'(x)\le-c_5 a\qquad (c_4 a\le x\le t_2).
$$
以下所用首尾点之间也有这个不等式。

取 $\epsilon=c_6 a$，$c_6$ 比 $\epsilon_0$ 充分小。除去方向离晶线至少 $\epsilon$ 的坏步，允许的步只能是向左的近横步和两类向下的近斜步。对三者都有
$$
                            \Delta(x+y)\le-c_7/m .                \tag{3}
$$
关键的反向检验如下。若一段行程首尾满足 $z_{\rm end}-z_{\rm start}=J>0$，则 $F_i(x_{\rm end})-F_i(x_{\rm start})\le-J$，所以 $x_{\rm end}>x_{\rm start}$。因 $1+f'\ge .3$，有
$$
                     (x+y)_{\rm end}-(x+y)_{\rm start}\ge J .      \tag{4}
$$
这里使用两个不同方向，(3) 用 $p_i$ 选择步，(4) 用图高决定净方向。

令 $\tau=C_8 d/(ma)$，其中 $C_8$ 是后选大常数。在 $z\ge\tau$ 取二进高度 $h=\tau,2\tau,\ldots$。若行程末点满足 $h\le z\le2h$，且曾有 $z\le h/2$，从末次低点后的下一点起用 ReachArea §3 的跳段。以 (3)–(4) 代替按图高逐步下降的要求，得到所用半径和 $b\ge c h$，未跳步总长至多 $C b$，末点的 $x$ 投影由半径和 $C B_h$ 支付。

若从种子起始终 $z>h/2$，且 $h>4H$，仍可从种子起用 (4)。若 $h\le4H$，则 $F_i(x_{\rm end})-F_i(x_{\rm start})\le2H$，所以 $x_{\rm end}\ge x_{\rm start}-C H/a$。连同 $z_{\rm end}\ge0$ 给出 $x+y$ 净增量至少 $-C H/a$。由 (3) 跳段后，未跳步总长至多 $C(H/a+b)$。故或者末点在
$$
                  |x-v|\le C_9 H/a,\qquad z\le 8H ,                \tag{5}
$$
或者 $b\ge H/a$，整段所用盘的中心投影都在距末点 $C b$ 内。后者仍用 ReachArea (3) 的不交区间选择，费用 $C B_h$。每级的 $3/m$ 加宽仍有同一界。需要时给 (5) 加宽固定格数。

由此得到三个结论。

* 对每个行程前缀有 $z\le C(H+\tau+\sqrt{d/(ma)})=o(1)$，因为超过 $4H$ 的所计层有 $c h\le b\le B_h\le C d/(m a h)$。所以行程不能穿过人工图管外端，内端由真实站点排除，$x=0$ 亦不可达。
* 全部到达点的体力模之和至多 $C M(H^2/a+d/(ma))$。厚度 $\tau$ 以内用分离和 $\sqrt d/m=o(\tau)$，(5) 直接用面积，其余用 $\sum h B_h\le C d/(ma)$。这一步没有用最大厚度乘整段长度。
* 在测力弧上，所有 $z\ge\tau$ 的到达点的 $x$ 投影加 $3/m$ 缓冲只占 $O(\sum B_h)\le C d/(m a\tau)\le C/C_8$ 的长度，因为 (5) 离测力弧有固定正距离。取 $C_8$ 足够大，两方向合计也少于测力弧长度的四分之一。这里的覆盖常数不依赖 $C_8$。

在余下正比例的位置中平均取 $t\in[t_1,t_2]$，把行程截在 $x<t$。越过 $x=t$ 的出口全在厚 $C\tau$ 的测力管内。该管法向余量足够，且由 $d/(ma)\le c_2 a^2$ 知 $\tau\le C m^{-2\zeta}$。用 ReachArea (1) 先在整条测力弧积分，再选 $t$，这类出口的总荷载至多 $C_N(M d/(ma)+m^{-N}Y)$。截短只会减少到达点。在截短的到达集中对 $p_i$ 的任一下水平集相加 $c_i^*$ 方向的平衡。内部跨线边同号，除上述出口外通向集合外的接触均有正的 $p_i$ 增量，体力按上文计，得 (2)。$\square$

## 3. 横截线和坏边的两个用法

在 (2) 的位置窗内取一段横截线高度范围 $J$，长度可比于 $H$，所有所计的边都在 $\mathcal A$ 中。那里的 $p_i$ 值也只跨过 $O(H)$，因为 $\kappa_i=O(a)$，窗的横宽为 $O(H/a)$。按 $p_i$ 积分 (2)，用 $d_{e,y}=2 c_1^*\cdot d_e-c_2^*\cdot d_e$，得到
$$
    \sum_{e\in\mathcal A}l_e d_{e,y}^2\le C\ell H P_H,\qquad
    \frac1{|J|}\int_J\lambda_y(\text{所计横段})\,dy\le C P_H .         \tag{6}
$$
$\lambda_y$ 在实际交点按 $l_e|d_{e,y}|$ 计。这里 $\mathcal A$ 中所有边靠近窗，$z\in[-C\sqrt d/m,2H]$，故两种斜坐标的积分长度都有上述界。

还可在 $\mathcal A$ 内只取一组边 $\mathcal D$，其**整边**在两种 $p_i$ 轴上的投影并各自长度至多 $L_0/\ell$。按同一方法积分，使用切向分量之差 $\epsilon_0 a$，得到
$$
                  \sum_{e\in\mathcal D}l_e
                             \le C L_0 P_H/a^2 .                  \tag{7}
$$
确实 $1\le C a^{-2}\sum_i|c_i^*\cdot d_e|^2$，每条边的坐标投影长度为 $|c_i^*\cdot d_e|/\ell$。此处不能以 (6) 的无角度损失代替 (7)。

**推论 2**　设 $ma^3/d\to\infty$，$a\le m^{-\zeta}$，$h=\lambda a^2$，$\lambda>0$ 固定充分小。在 $[-5h/2,-2h]$ 的起始区间有
$$
       \frac2h\int_{-5h/2}^{-2h}\lambda_y\{|x|\le12a\}\,dy
           \le C_N\left[M\left(a^3+\frac d{ma}\right)+m^{-N}Y\right].
                                                                    \tag{8}
$$
这里 $y=0$ 是当前孔的真实支撑线。因为所计接触满足 $c_\lambda a\le |x|\le13a,\ z\le C a^2$，可按 (2) 证明直接取这整个右侧区域为种子，并要求 $y\le-1.9h$。取 $\epsilon_0$ 充分小得 $p_i\le-h$。其余证明只用种子横宽 $O(a)$、高度 $O(a^2)$、该 $p_i$ 上界和图管性质，故在 (5) 中用宽 $O(a)$ 高 $O(a^2)$，费用 $O(Ma^3)$。积分同 (6)，左侧反射另算，得 (8)。此处没有在 (2) 中把 $H$ 超出小常数倍 $a^2$ 的条件直接略去。

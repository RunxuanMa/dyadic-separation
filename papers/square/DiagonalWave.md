# 沿两组斜边的周期位移与有限个算术例外

## 1. 结论

取[紧排分类](TightRows.md)的交错格，必要时交换坐标，使 $M\ge k$。于是
$$
 X=\{(iv,jh):0\le i\le M,\ 0\le j\le k,\ i+j\equiv p\bmod 2\},
 \quad v=\frac{k}{\sqrt{M^2+k^2}},\quad h=\frac{M}{\sqrt{M^2+k^2}},
 \quad Mv=kh=\ell,\qquad 1\le M/k<\sqrt3 .
$$
仍在放大方形中取间距一，得分 $S$ 在缩回单位方形后计算。令 $g=\gcd(M,k)$，$D=3k^2-M^2>0$。本文的 $D$ 为正，符号与[水平满排的筛选](ZigzagTest.md)中的平方差相反。若原构型为刚核，则 $g=1$，或 $g=2$ 且 $p=0$。

**定理。** 当 $k$ 充分大时，如果这个刚核不属于第 4 节的 34 条算术序列之一，就有一个所有点距严格大于 $1/\ell$ 且得分严格大于 $S(X)$ 的单位方形构型。特别地，可能见证真跳跃的这类刚核必须有
$$
 0<3k^2-M^2\le263.
$$
该结论不要求预先知道最优构型，也不预设近饱和。每条序列仍有无穷多个成员。后续[剩余族筛选](ResidualRows.md)与[整体匹配](SurfaceMatching.md)表明，最终七族的充分大成员达到装填端点，不贡献内部跳跃。

## 2. 有限尺寸的严格比较

设整数 $L,R$ 满足
$$
 z=\frac LM\in(0,1),\quad
 \delta=\frac12\left(\frac LM+\frac Rk\right)>0,\quad
 \tau=z-\delta,\quad
 \gamma=\operatorname{dist}(\tau,\tfrac12\mathbb Z).
$$
若存在 $0<A<1/16$ 使
$$
 \boxed{\qquad
 \gamma>\delta,\qquad
 A z<v(2v-1),\qquad A(\gamma-\delta)^2>8v^2h^2\delta ,
 \qquad} \tag{1}
$$
则有定理所述的严格竞争者。

令 $\psi(t)=1/2-\{t\}$，在整数处改取零。取参数 $c$ 在 $[0,1]$ 均匀分布，定义
$$
 F_c(t)=\tfrac12(\psi(t+c)+\psi(t-c)).
$$
这是奇函数，周期一，绝对值至多 $1/2$，对每个 $t$ 都有 $\mathbb E_c F_c(t)=0$。排除使下文某个自变量发生跳变的有限个 $c$。在用到的任意两点有
$$
 F_c(t+u)-F_c(t)\in-u+\tfrac12\mathbb Z,\qquad
 F_c(t+u)-F_c(t)\ge-u\quad (u\ge0). \tag{2}
$$
第一式保留了每个跳跃为半整数的信息，第二式来自所有跳跃向上。取
$$
 P_{ij}=A F_c\left(\frac{Li}{2M}+\frac{Rj}{2k}\right),\qquad
 Q_{ij}=A F_c\left(\frac{Li}{2M}-\frac{Rj}{2k}\right).
$$
位移 $(U,V)$ 由 $vU+hV=P,\ vU-hV=Q$ 给出，移动后的构型记 $Y_c$。

**墙。** 在 $i=0,M$，两个自变量之和为整数，故 $P+Q=0$。在 $j=0,k$ 时两自变量之差为整数，故 $P-Q=0$。其余坐标到相应墙至少有 $1/2$ 的余量，$|U|,|V|\le A$。

**斜边。** 沿 $(i,j)\to(i+1,j+1)$，$P,Q$ 的自变量分别增加 $\delta,\tau$。距离平方的增量为
$$
 2\Delta P+\frac{(\Delta P+\Delta Q)^2}{4v^2}
           +\frac{(\Delta P-\Delta Q)^2}{4h^2}.
$$
若 $\Delta P>0$，增量为正。否则由 (2)，$|\Delta P|\le A\delta$，$|\Delta Q|\ge A\gamma$，故增量至少为
$$
 -2A\delta+\frac{A^2(\gamma-\delta)^2}{4v^2h^2}>0 .
$$
另一斜向 $(i,j)\to(i+1,j-1)$ 交换 $P,Q$ 即可。

**非接触点对。** 同排跨两列时，两个自变量都增加 $z$，因此新横距至少为 $2v-Az/v>1$。跨两排或更多时纵距至少为 $2h-2A>1$，跨三列或更多时横距至少为 $3v-2A>1$。奇偶限制下，这已检查全部点对。

**得分。** 每个点的平均位移为零。由欧氏距离凸性，所有点对的平均距离均不减，原有接触的距离则几乎处处严格增加。因此 $\mathbb E S(Y_c)>S(X)$，存在严格改善得分的严格增距构型。事实上，在相邻两个跳变参数之间，位移是常数，故这个平均也可写成有限个正权重的加权和。

## 3. 一致排除大平方差

记 $M=gX_0,\ k=gY_0$，$d=3Y_0^2-X_0^2=D/g^2$。取整数 $l,r$ 满足 $lY_0+rX_0=1$，并置 $a=X_0 l+3Y_0 r$。则
$$
 a^2-3=d(3r^2-l^2),\qquad \frac{l}{X_0}=\frac{3k/M-a}{d}. \tag{3}
$$
选择正整数 $b$，取 $L=bl+t X_0,\ R=br-tY_0$，用整数 $t$ 把 $z$ 归入 $[0,1/g)$。有
$$
 z=\frac1g\left\{b\,\frac{3k/M-a}{d}\right\},\qquad
 \delta=\frac{gb}{2Mk}. \tag{4}
$$

先设 $\sqrt d\ge180$。令 $\lambda=\operatorname{dist}(2l/M,\mathbb Z)$。由 (3)，任意整数 $u$ 对应的 $B=2a+gdu$ 都满足 $d\mid B^2-12$。因 $d>12$ 且 12 不是平方，$|B|\ge\sqrt d$。故
$$
 \lambda\ge\frac{\sqrt d-6}{gd}>0 .
$$
取 $b=\lceil1/(3\lambda)\rceil$。若 $\lambda\ge1/3$ 则 $b=1$，否则 $1/3\le b\lambda<2/3$。故
$$
 \operatorname{dist}(z,\tfrac12\mathbb Z)\ge1/6,\qquad
 b\le 1+\frac{gd}{3(\sqrt d-6)}<0.36g\sqrt d .
$$
这里利用了 $2/g$ 为整数。由 $g\le2$ 和 $D\le2k^2$，一致有 $\delta=O(1/k)$，因而充分大时 $\gamma-\delta>0.16$。

现在所需的 $A$ 下界为 $8v^2h^2\delta/(\gamma-\delta)^2=O(1/k)$。若 $M/k<3/2$，则 $v(2v-1)$ 有固定正下界，故可满足 (1)。若 $M/k\ge3/2$，则下界至多为
$$
 \frac{2gb}{3k^2(0.16)^2}
 <\frac{D}{16k^2}
 \le v(2v-1).
$$
中间一步用 $gb<0.36D/\sqrt d$ 和 $\sqrt d\ge180$。末步由 $2v-1=D/((M^2+k^2)(2v+1))$ 及 $v\ge1/2$ 得到。因为 $0<z<1$，上述严格不等式保证能选到 $A$。

## 4. 剩余参数的有限筛选

在 $d<180^2$ 时，反复对 $(X_0,Y_0)$ 施加
$$
 (X,Y)\longmapsto(2X-3Y,2Y-X)
$$
直到首次 $X<Y$，记最后一对为 $(x,y)$。每步保持 $3Y^2-X^2=d$ 与互素性。当 $Y<X<\sqrt3Y$ 时，新的第二分量严格减小且为正。当 $X=Y$ 时，下一步得到 $(-Y,Y)$。故 $-y\le x<y$，$2y^2\le d$，$1\le y\le128$。给定这一对时，所有原参数由
$$
 (M,k)=g\,T^s(x,y),\qquad T(x,y)=(2x+3y,x+2y)
$$
产生，取适当的非负整数 $s$。在初始对上解 $ly+rx=1$。每次应用 $T$ 时令 $(l,r)$ 变为 $(2l-3r,2r-l)$，则等式保留且 $a=xl+3yr$ 不变。

固定 $(g,x,y)$ 和 $b\ge1$，沿 $s\to\infty$，$M/k\to\sqrt3$。由 (4)，
$$
 z\longrightarrow z_b=\frac1g\left\{b\,\frac{\sqrt3-a}{d}\right\},
 \qquad \gamma\longrightarrow \gamma_b=\operatorname{dist}(z_b,\tfrac12\mathbb Z).
$$
两个极限都严格正，因为 $\sqrt3$ 无理。又
$$
 k^2v(2v-1)\longrightarrow D/16,\qquad
 k^2\,8v^2h^2\delta\longrightarrow\sqrt3\,g b/4 .
$$
所以只要
$$
 \boxed{D\gamma_b^2>4\sqrt3\,g b z_b} \tag{5}
$$
便可在足够大的成员上选到满足 (1) 的 $A$。这里 $D=g^2d$。所有初始对只有有限多个，故各自的充分大门槛可统一。

[整数筛选脚本](../../scripts/check_diagonal_wave.py)对每个互素初始对和两个 $g$ 检验 (5)，只用整数平方根和 $\mathbb Q(\sqrt3)$ 的精确符号判断。剩下的三元组按 $(D,x,y)$ 排列如下。

**$g=1$，共 27 组。**

$$
\begin{array}{rrrr}
(2,-1,1) & (3,0,1) & (11,-1,2) & (11,1,2)\\
(23,-2,3) & (23,2,3) & (26,-1,3) & (26,1,3)\\
(39,-3,4) & (47,1,4) & (59,-4,5) & (66,-3,5)\\
(71,2,5) & (74,1,5) & (83,-5,6) & (107,1,6)\\
(111,-6,7) & (122,-5,7) & (143,-7,8) & (143,2,7)\\
(146,1,7) & (179,-8,9) & (191,1,8) & (194,-7,9)\\
(219,-9,10) & (242,1,9) & (263,-10,11)
\end{array}
$$

**$g=2$，共 7 组。**

$$
\begin{array}{rrrr}
(8,-1,1) & (12,0,1) & (44,-1,2) & (44,1,2)\\
(92,-2,3) & (104,1,3) & (156,-3,4)
\end{array}
$$

因为 $\gamma_b^2\le z_b/4$，(5) 要求 $b<D/(16\sqrt3\,g)$。对表内参数，该上界小于十，所以继续提高频率并不能使表内候选通过 (5)。此结论针对这一种位移和这一组充分不等式，未对其他位移作出限制。

## 5. 对跳跃问题的含义

例如初始对 $(-1,1)$ 的 $g=1$ 序列给出 $(M,k)=(1,1),(5,3),(19,11),(71,41),\ldots$，相应点数为 $2,12,120,1512,\ldots$。这些点数中有些可能达到最大可行间距，而跳跃点必须严格位于可行区间内部。

另一方面，有无穷多条递推序列被 (5) 或第 3 节排除。可取 $g=1$、$x=1$、任意偶数 $y\ge130$，再令 $s$ 足够大。所有这些构型都是最小刚核，且间距严格位于可行区间内部，但严格竞争者的得分更高。由于 $T$ 在模二下交换两个分量，选取奇数 $s$ 就能使 $M$ 为偶数，得到长短排交替的例子。

本文中的筛选与有限样本采用整数核验，解析证明未作 Lean 形式化。

# 把首层排高表的第七个整数参数放回原孔

[SlitCapacity (9)](SlitCapacity.md) 的 $k=7$ 有一个优势。**在同一个孔宽上**，有首列固定的一张表已经达到一般整表的解析上界。可在这里使用 [EmptyColumns](EmptyColumns.md)，不必先解出 $\sqrt3$ 附近的整个容量函数。本篇先核对几何参数。这里的 $7$ 是表中最后阶段的单位步数，与物理竖排数及多窗计数无关。

## 1. 范围

取 [ExplicitHole](ExplicitHole.md) 的全部记号，$r=\sqrt{b/\pi}$。用 $D=A/\sqrt3,\ R=B/\alpha,\ T=1/(2\sqrt3)$。则该文定理 1 的半径范围可改为
$$
            0\le r\le .0026,\qquad .999r\le A<B\le1.001r
                          \quad(r>0).                             \tag{1}
$$
$A,B$ 仍严格递增，$2D<R<3D$。对任一内部紧正孔带，关于面积的严格嵌套和支撑值的双边 Lipschitz 估计均成立。特别是有唯一 $b_7$ 使
$$
  R_7=T-2/7=R(b_7),\qquad
  .002960<R_7<.002961,\qquad
     E_7=\Theta(R_7)=1+\left(\frac{7-\sqrt{13}}6\right)^2,
 \qquad 1.32006339<E_7<1.32006340 .                              \tag{2}
$$
这里是原孔的第一层。能量略高于 $1.296$，不可将 (2) 当作 $R\to0$ 的极限。

## 2. 半径与梯度

沿用 ExplicitHole §1 的 $h,U,H,t_a$。最大半径 $r_+\le\sqrt{\pi/2}\,r<.00327$，$0<r\le.0026$。由该文 (2) 和 $\|D^2U\|\le2\pi r$，此圆盘内 $H$ 的径向导数仍在 $[1.7t,1.8t]$。同一半径 $t$ 上 $h$ 的振幅至多 $.121 t^4$。于是以 $w_*=r_+-r_-$ 记径向极差，有
$$
 .85r_+ w_*\le .121r_+^4+8\pi r_+^2 w_*,
             \qquad w_*<.16 r_+^3.
$$
从轴到 $\pi/6$ 方向，在半径 $A$ 处 $h$ 降低超过 $.086A^4$，而 $U$ 的差小于 $.014A^4$。故严格斜宽和 (1) 成立。两孔的面积对称差 $D_*$ 引起的势差至多 $.00327 D_*$，指各自减去中心值后。若大孔与小孔的 $t_a$ 之差不超过此量，在大孔径向较长的方向上，半径平方差至多 $2\cdot.00327D_*/.85$，积分得到大孔多出的面积小于 $D_*/2$，不可能。由此严格嵌套。再用 [ThresholdMotion §2](ThresholdMotion.md) 的方向平均，把该处的 $.00164$ 改为 $.00327$，平方半径差的下界所用分子系数为 $.85/\pi-2\cdot.00327>0$。这些估计给出所说连续性及双边估计，零孔处连续性用 (1)。在 $r=.0026$ 处 $R>.00299$。据此由 SlitCapacity 推论 2 即得 (2)。

## 3. 四墙流函数的余量

这里的关键是让 [WeightedSurface (8)](../../paths/WeightedSurface.md) 的常数 $.598$ 仍有严格余量。用
$$
      x_0=.0108,\qquad z=(x_0/x)^2,\qquad
       \phi(x,y)=\frac{1-z}{1-4x_0^2}\int_0^y f_a(x,t)\,dt
                        \quad(x_0\le x\le1/2,\ 0\le y\le x).
$$
其余对称及截断如 ExplicitHole §2。置 $F=a f_a$，$F=H-t_a>0$ 于此扇区，$0\le F_x\le h_x$。来自面积和半径估计的损失是
$$
    0\le h-F\le 6.04\cdot10^{-6}+3.01\cdot10^{-5} x,\qquad
                        0\le t_a\le6.04\cdot10^{-6}.               \tag{3}
$$
把 $\partial_y\phi,\partial_x\phi$ 分别除以 $f_a/(1-4x_0^2)$，所得均非负，第一项是 $1-z$，第二项由 $\int_0^y h_x(x,t)\,dt\le h(x,y)$ 控制为
$$
     (1-z)\frac{h(x,y)}{F(x,y)}+
                      2z\frac{\int_0^y F(x,t)\,dt}{x F(x,y)} .    \tag{4}
$$
我们证明 (4) 至多 $\sqrt{1+2z-z^2}$。

**小横距。** 若 $x\le .05$，则 $.877|X|^2\le h(X)\le .885|X|^2$，$X=(x,y)$。故 $F\ge(1-.075z)h$。记 $u=y/x,\ \gamma=t_a/x^2\le .052$。用 $0\le U(X)-U(0)\le\pi r|X|^2$，有
$$
   \frac{\int_0^y F(x,t)\,dt}{x F(x,y)}
       \le \frac{.885(u+u^3/3)-\gamma u}{.868(1+u^2)-\gamma}
       \le .68 .
$$
事实上 $(u+u^3/3)/(1+u^2)$ 非减。在 $u\ge .68$ 时先令 $\gamma=0$ 验证交叉相乘式，再恢复 $\gamma$ 只会更有利。$u\le .68$ 时丢掉分子减项，分母改用 $(.868-.052)(1+u^2)$ 即可。于是 (4) 至多
$$
            1+\left(.36+\frac{.075(1-z)}{1-.075z}\right)z .
$$
括号在 $z\le .75$ 时至多 $.5$，在 $z\ge .75$ 时至多 $.39$。分别在 $[0,.75]$ 和 $[0,1]$ 用根式凹性及右端值验证。

**较大横距。** 若 $.05\le x\le1/2$，则 $z<.047$。使用 ExplicitHole §2 的
$$
      .48x^2\le h(x,0)\le .882x^2,\qquad .72\le h_{yy}\le1.764 .
$$
上界由 $\operatorname{arsinh}$ 在非负半轴上凹，先对 $1/2\pm x$ 平均，再对 $d=1/2\pm y$ 用 $d\operatorname{arsinh}(.5/d)$ 的凹性。故 $h(x,y)\le1.764 x^2$。函数 $t\mapsto h(x,t)$ 比弦低至少 $.36t(y-t)$，积分给出
$$
 \frac{\int_0^y h(x,t)\,dt}{x h(x,y)}
 \le \frac{u}{2}\left(1+\frac1{1+.4u^2}\right)
                         -\frac{.06u^3}{1.764}.
$$
右边首项非减，分两段用首项上界和次项模的下界。由 (3) 及 $h\ge .48x^2+.36y^2$ 得
$$
  \int_0^y h(x,t)\,dt\le kx h(x,y),\qquad F\ge(1-\epsilon z)h,
  \qquad
  (k,\epsilon)=
    \begin{cases}
    (.72,.38) & u\le .8,\\
    (.841,.256)&u>.8 .
    \end{cases}
$$
故 (4) 至多 $(1+(2k-1)z)/(1-\epsilon z)\le1+.95z\le\sqrt{1+2z-z^2}$。合并得
$$
      (1-1/\sqrt3)|\nabla\phi|
         \le\frac{\sqrt2(1-1/\sqrt3)}{1-4x_0^2} f_a
                          < .597996 f_a<.598 f_a .                 \tag{5}
$$
所有小数视为有理数，参见[有理界核算](../certificates/seventh_radius.py)及原 [explicit_hole.py](../certificates/explicit_hole.py) 对双曲反函数的核算。

## 4. 适用的几何结论

(5) 保证 ExplicitHole §3 中加权 BV 估计的余量仍为正，保留 $-\mu(K)$ 和原来的墙迹、壁带校正，得整个 (1) 范围上的带权表面界和正缺陷系数。其余输入逐项按该文 §4 核对。外部权下界、近边导数和阈值比较由本篇 §2 和凸性给出。$A,B<.003$，比值仍在 $(.99,1.01)$，$R<.0031<.02$。因此四十倍缓冲的外部小块、首次转向路径和近墙反射可照用。矩形接头用 (1) 和 $2D<R$，所需稍大孔用严格嵌套。得到 [SlitTables 定理 1](SlitTables.md) 的两种亏损估计及右迹结论。此处只扩大本篇和下篇明列的输入范围。

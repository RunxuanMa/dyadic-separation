# 斜切点上方各横位置的短截力

为在 [ClippedPorts](ClippedPorts.md) 中分段相加，要用与每段宽度相配的截力。靠切点正上方时先从较宽的中心起始段传过来。偏心时分别取各自的起始段，再随高度变换截线权。这样在一个高度带上，距切点横距从零变到带高的平方根，所需的截力上界相同。

## 1. 全部位置

用 [NarrowStress §1](NarrowStress.md) 的假设，在四个斜切点中任取一个。取 $Y=1$，$d$ 有界，$M=m^2\max|f_i|$，包括 $M=0$。固定 $0<\zeta<1/100$，$0<\epsilon<\zeta/10$。切线为局部横轴，外法向为纵轴，位置量取单位方形长度。令
$$
   m^{-2/7}\le r\le m^{-\zeta},\qquad
   |v|\le C_0\sqrt r,\quad H=\max(r^{4/3},v^2).
$$
此处 $v$ 是横坐标。$C_0\ge1$ 可以为任意固定常数。用 $\lambda_y$ 计与高度 $y$ 相交的实际接触的法向力模，回避所有站点。令 $L=\log(2m)$。

**定理 1**　存在 $c>0$，使
$$
 \boxed{\quad
  \sup_{-c H\le y\le C_0 r}
       \lambda_y\{|x-v|\le C_0 r\}
    \ \le\ C\left[m^\epsilon M r^2+
                           \frac{L}{m^2 r^{7/2}}\right].
       \quad}                                                      \tag{1}
$$
特别地，若 $M\le C m^{-\nu},\ 0<\nu\le .30$，则右端可用 $C m^{\epsilon-\nu} r^2$。本篇外侧的 $x,y$ 区域都在中央开带内，切向流及法向力的局部粗界均为常数，见 [TangentCuts §1](TangentCuts.md)。

## 2. 传到高度 $c H$

只看 $v\ge0$。若 $v\le 2r^{2/3}$，先在 [NarrowStress (1)](NarrowStress.md) 取 $a=r^{2/3}$，可用的幂次余量至少是 $\min(2\zeta/3,1/105)$。于是 $|x-v|\le r^{2/3}$、$|y|\le c H$ 各截线上已得 (1)，因 $a^3=r^2,\ a^{-4}=r^{-8/3}$。此处及下文 $c$ 可先取小。

若 $v>2r^{2/3}$，取
$$
         a=v,\qquad b=c_0\min(v,m^\epsilon r^2/v^2)
$$
其中 $c_0$ 是固定小常数。我们在 $|x-v|\le b,\ -c v^2\le y\le c v^2$ 得
$$
          \lambda_y\{|x-v|\le b\}\le
               C\left(M b v^2+\frac{L}{m^2 v b^3}+m^{-5}\right).
                                                                    \tag{2}
$$
这里 $v$ 可小于 $m^{-1/6}$，故要重新检查 NarrowStress (2) 的尺度。几何和所用矩形照该文 §§2–3，$h_0=v b$，先选大常数 $K$ 再取 $c_0$ 小。在较左和较右的侧区分别作截断。在起始带 $z=y-f(x)\lesssim h_0$，$y=f(x)$ 为孔边图，用 [TiltedArea (6)](TiltedArea.md)。它的输入 $d/(mv)\ll v b$，且 $v$ 有固定幂次上界，$C K h_0$ 小于所需的 $v^2$ 的固定小倍。起始余项 $M d/(m v)$ 由 $M b v^2$ 吸收。具体有
$$
      m b v^3\gtrsim m r^{8/3},\quad
      b\gtrsim r^2/v^2,\qquad
      v^2/b=O(v+m^{-\epsilon}).
$$
对 $y$ 在规定范围内的任意目标线，NarrowStress (4) 的切向误差照收 $C L/(m^2 v b^3)$。在距图至少 $c' v^2$ 的高处，坏格的两组单位箱交叉数项在迭代中的系数至多 $C L^2/(m b v^4)$。低处在图高 $h_0$ 到 $c'v^2$ 的二进层，按该文 (5) 的两个斜向和一个法向的投影并长作 Cauchy，给 (6) 中的项。这里核对所需三项
$$
       m b v^4\gtrsim m r^{10/3},\qquad
       m h_0^2\gtrsim m r^3,\qquad
       m^2 b^3 v^5\gtrsim m^2 r^{11/2}.
$$
第一项处理高处，第二项吸收低处根号内的 $M/(m v h_0^2)$，第三项使 Young 余量可吸收到 $M b v^2$，同时给上一级截力的系数固定幂次节省。各层均可选 $m^{-N}$ 任意小尾项。以上三项都按固定正幂增长。这就按该文 (4)–(6) 的有限次嵌套得 (2)，没有用原文在 $a=m^{-1/6}$ 处终止的指数判断。

由 $b v^2\le C m^\epsilon r^2$ 及 $v b^3\gtrsim r^6/v^5\gtrsim r^{7/2}$，(2) 已是 (1) 的上界。在两种情形中，起始横宽都大于 $C_0 r$。

## 3. 向上传递

从 $h=c H$ 开始，$h_i=2^i h$，至覆盖 $C_0r$，若初始已覆盖则结束。在 [TangentCuts (7)](TangentCuts.md) 中平移权的中心，采用
$$
           W_i=C_1 r(r/h_i)^{3/4},\qquad
           \phi_i(x)=\exp\big(1-\sqrt{1+((x-v)/W_i)^2}\big).
$$
第一种情形 $W_0\le C r^{3/4}=o(r^{2/3})$。第二种情形有
$$
    W_0/v\le C r^{1/12},\qquad W_0 v^2/r^2\le C .
$$
所以 $W_0/b=O(r^{1/12}+m^{-\epsilon})$。起始横段外的尾项可吸收任意负幂，局部以外同理。每次都从 $[h_i/2,h_i]$ 传到 $[h_i,2h_i]$，相关点距孔至少 $c'h_i$，只用切线是支撑线。位置平移不影响该文截断高度测试。其迭代系数为
$$
     C\left(\frac{h_i}{W_i}+
          \frac{L^2}{m W_i h_i^2}+\frac1{(m W_i)^2}\right).
$$
第二项的最大值至多 $C L^2/(m r^{41/12})=O(L^2m^{-1/42})$。取 $C_1$ 大，第一项最大值小于 $1/8$，所有系数的和有界。下截线原值的系数一由同一个 $\phi_i$ 保持，下一段权只会减小。由 TangentCuts §3 的迭代，所付费用除尾项外至多
$$
              C\sum_i\left(M h_i W_i+\frac{L}{m^2 h_i W_i^2}\right)
                 \le C\left(M r^2+\frac{L}{m^2 r^3}\right).
$$
权在目标短截线上有一致正下界。合并 §2 即证 (1)。最后的特例用 $m^{-2+\nu} r^{-11/2}\le m^{-2+.30+11/7}=o(1/L)$。$\square$

# 偏心短截线的起始高度

[SmallCuts](SmallCuts.md) 偏离中轴时使用厚度 $v b$ 的起始带。若目标截线允许体力 $O(Mba^2)$，可以把起始带抬高到 $v\sqrt{vb}$，同时保留短截线的横宽 $b$。

## 1. 结论

取 [SinglePort §2](SinglePort.md) 的几何和平衡条件，$d\le D_0$，各常数固定。$L=\log(2m),\ Y=B_y+F,\ P_*=(B_x+F)/m^2$。设
$$
    m^{-.14}\le b\le a\le m^{-\zeta},\qquad a^2/b\le m^{-\zeta/2},
               \qquad c_0a\le |\xi_0|\le C_0 a
$$
且 $0<\zeta<.001$。单位方形上当前孔最高点的纵坐标记作 $y_*$。取 $y_*-b^2\le y\le y_*+C_0a^2$。对任意给定常数 $C_2,N>0$，实际水平截线上的竖力满足
$$
 \boxed{\quad \lambda(y)\{|\xi-\xi_0|\le C_2 b\}
        \le C\big(M b a^2+L a^{-3/2}b^{-5/2}P_*+m^{-N}Y\big).\quad}   \tag{1}
$$
反射可用于下尖。常数可依赖上述固定参数。$N>6$ 时 SinglePort §2 的原截线结论也允许用 $m^{-N}Y$，按 SmallCuts 任增固定嵌套次数及测力弧的幂次即可。

## 2. 证明

翻转横轴后取 $v=\xi_0>0$，置 $r=\sqrt{v b}$。若 $v/b$ 有固定上界，用 SinglePort (3) 及有限覆盖。以下取 $v/b\ge K^2$，$K$ 足够大。于是 $v\ge K r,\ b\le r\le v$。

在 [SmallCuts §§2–3](SmallCuts.md) 的偏心起始带中，**只在选择起始线时**以 $r$ 代该处短宽。带厚 $H=v r$。该文 (2)–(3) 的横向区域 $|\xi-v|\le12 r$ 覆盖所需横段和所有嵌套的过渡区，且离孔至少 $c H$。取 $K$ 足够大可使整带低于 $y_*-b^2$，因为 $y_*-f(v)\ge c v^2$ 且 $H/v^2\le1/K$。该文 (3) 所付的体力为
$$
              O\left(M\left(vr^2+\sqrt{d/(m v)}\right)\right)
                               =O(M b a^2).
$$
这里 $v r^2=v^2 b$，而 $\sqrt{d/(mv)}=o(b^3)$ 由 $v\ge b,\ m b^7\to\infty$。起始带存在性仅用该文偏心部分的曲率、倾斜行走和固定弧测力，$v\ge Kr$ 与薄管条件已足够。若直接使用原定理参数，可取该处长尺度为 $a$，由 $b\le r\le v\le C_0 a$ 用固定倍数调整覆盖。选线在厚度 $H$ 的固定比例区间上按平均值进行，故可逐层使用。

向上嵌套时横向半宽仍在 $C b$ 和 $2C b$ 之间，$C>C_2$ 固定，可预先增大 $K$。竖向总高度 $O(a^2)$。横向过渡区及物理定宽邻域到孔的距离至少为 $cH$，由 [ChainBlocks (3)](ChainBlocks.md) 行列的误差上确界和各至多 $C L/H$。此处 $mH\gtrsim m b^2$。按 [ClampedCuts §§2–3](ClampedCuts.md) 原证明，用实际截断高度及支撑的水平测试，取嵌套参数 $u<u'$，相邻差为固定常数。得
$$
 Z_u\le C\left(M b a^2+\frac{L}{H b^2}P_*+m^{-N}Y\right)
       +C\left(\frac{a^2}b+\frac{L^2}{m b H^2}+
                         \frac1{(mb)^2}\right) Z_{u'} .
$$
三项依次来自大竖分量边、行列相交的例外边和上下截线的部分边。截线若位于起始平均带内仍按嵌套的两个底界之间另取更低的起始线。$H\ge b^2$，故末括号有固定幂次节省。嵌套足够多的固定次数并用全局界 $Y$ 得 (1)。$\square$

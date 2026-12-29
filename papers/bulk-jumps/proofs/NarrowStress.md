# 六个切点旁的短截线传力

这里把 [TiltedArea](TiltedArea.md) 的斜向截力用两次。第一次在离孔很近的窄带中测量起始力。第二次在有缺陷的侧区测量所有例外边的总荷载。后一项用两个方向上的**投影并长**。若只用例外行列的笛卡尔积计边，在下述最小尺度已经不能闭合。

## 1. 同心长段和偏心短段

沿用 TiltedArea 的单位方形坐标，任一切点是原点，$x$ 沿晶向切线，$y$ 朝外，孔的图为 $y=f(x)$，$z=y-f(x)$。只取固定亏损上界 $d\le D_0$。$T_0$ 在原水平切点取 $X=B_x+\sum |f_i|$，在四个斜切点取 $Y=B_y+\sum |f_i|$。$M=m^2\max|f_i|$，$L=\log(2m)$，$\lambda_y$ 按实际边与截线的交点计法向荷载 $l_e|d_{e,y}|$。取任意固定 $0<\zeta<1/50$，$C_0\ge1$。下面常数一致，可依赖这些固定量及孔带。

**定理 1**　有固定 $c_0,c_1>0$ 使以下两式成立。$a,b$ 在本篇均表示长度。

1. $m^{-1/5+\zeta}\le a\le m^{-\zeta}$ 时，
$$
     \boxed{\quad
       \sup_{|y|\le C_0a^2}\lambda_y\{|x|\le C_0 a\}
         \le C\left(M a^3+\frac{L T_0}{m^2 a^4}\right).
               \quad}                                            \tag{1}
$$
2. $m^{-1/6}\le a\le m^{-\zeta}$，$a/C_0\le |v|\le C_0 a$，$m^\zeta a^2\le b\le c_0 a$ 时，
$$
     \boxed{\quad
       \sup_{-c_1a^2\le y\le C_0 a^2}\lambda_y\{|x-v|\le b\}
         \le C\left(M b a^2+\frac{L T_0}{m^2 a b^3}\right).
               \quad}                                            \tag{2}
$$
上确界只用避开站点的截线。特别地，若 $M\le C m^{-\nu} Y$，$0<\nu\le1/6$，在斜切点 (1)、(2) 右边可分别用 $C m^{-\nu}Y a^3$、$C m^{-\nu}Y b a^2$。后者用
$$
         \frac{L m^\nu}{m^2 a^3 b^4}
              \le L m^{\nu-1/6-4\zeta}.
$$
前者用 $L m^{-2+\nu}a^{-7}=o(1)$。只用 (1) 时不需 $a\ge m^{-1/6}$。

## 2. 同心长段和短段的基本比较

(1) 直接用 [ClampedCuts §§2–4](ClampedCuts.md)。先按固定倍放宽 $a$，使目标高度落在宽段的定倍小高度内。用 TiltedArea (8) 的起始项，$d/(ma)=o(a^3)$。该处是欧氏高度，原来 $w$ 坐标上的固定系数可吸收。两个横向过渡区均有离孔余量 $\gtrsim a^2$，故迭代系数
$$
                    C\left(a+\frac{L^2}{m a^5}+
                                 \frac1{(ma)^2}\right)
$$
有固定幂次节省。切向及法向的局部截线粗界分别为 $C T_0,C Y$，由 [TangentCuts §1](TangentCuts.md)。[ChainBlocks (3)](ChainBlocks.md) 的箱界亦可旋转。与原 ClampedCuts (1) 相比，这一步改了最小 $a$ 和起始项，所用推导只需上述系数和 $ma^2\to\infty$。在水平尖用 $Y\le C m^3 T_0$ 吸收任意负幂尾项，这是 [IntegerPaths (2)](IntegerPaths.md) 的换轴式。

以下证 (2)，取 $v>0$。令 $h_0=a b$。取大固定数 $K$ 使
$$
             |f(x)-f(v)|\le K h_0/4
                       \qquad (|x-v|\le12 b).
$$
先固定 $K$ 再取 $c_0$ 充分小。于是 $f(v)+2K h_0<-2c_1a^2$，在下面矩形的下界处，所有点都离孔至少 $c h_0$。对 $0\le u\le1$ 记
$$
    \mathcal R_u=\{|x-v|\le(3+4u)b,\
      f(v)+(K-u)h_0\le y\le(C_0+1+u)a^2\}
$$
并以 $Z_u$ 表示其中实际法向截力的上确界。在以下估计中 $u<u'$ 差为固定数。取 $y_0$ 在两个下界间中间一半。由 TiltedArea (6) 可取起始线在 $|x-v|\le10 b$ 的传力至多
$$
                       C_N(M b a^2+m^{-N}Y) .                     \tag{3}
$$
确实按 $H=2 K h_0$ 应用，$H/a=2K b$，$H^2/a=4K^2 a b^2=O(b a^2)$，$d/(ma)=o(b a^2)$，且 $H$ 在 TiltedArea 所需范围，因 $c_0$ 可减小。$|x-v|$ 的倍数要求可先按 $10$ 取，避免 $K$ 与图高小常数相互依赖。

在 $\mathcal R_u$ 的任意目标高度使用 [ClampedCuts (3)–(5)](ClampedCuts.md) 的截断测试。这里列出各项与截力的关系，以明确不能在低处直接用长段估计。在物理坐标令 $B$ 为高度截在 $y_0$ 与目标线之间的函数，$p$ 为该文的格排修正（不是以下的斜坐标）。$\phi$ 是从一到零的切向截断，过渡在两横界之间，离外界有固定比例缓冲。对实际法向截力用 $\phi$ 作差，再减去用 $\phi'p$ 测试的切向平衡，符号同该文 (4)。得到
$$
 \begin{split}
     Z_u\le{}& C_N(M b a^2+m^{-N}Y)
              + C\frac{L T_0}{m^2 a b^3}\\
             &+C\left(\frac{a^2}b+\frac1{(mb)^2}\right)Z_{u'}
               +\frac C{m b}
                     \sum_{e\in\mathcal D}l_e |d_{e,y}| .         \tag{4}
 \end{split}
$$
$\mathcal D$ 为横向过渡区内、$|d_{e,y}|<1/2$ 且至少一端距公共参考格超过 $1/100$ 的相关边，全部保留定宽格缓冲并在 $\mathcal R_{u'}$ 内。逐项核对如下。

* 起始线用 (3)，整个测试支撑的体力上界为 $C M b a^2$。两端切边的一阶积分替换由 $\|\phi''\|_\infty\le C/(mb)^2$ 及截力给出。
* $|d_{e,y}|\ge1/2$ 的边总荷载至多 $C m a^2 Z_{u'}$，用横截线积分，单边系数 $C/(mb)$。
* 近横接触在非例外处两端必同排，故 $\Delta B=\Delta p$，一阶项相消。例外处保留 $C|d_{e,y}|/(mb)$。两种情况下其余项最多是 $C|d_{e,x}|/(mb)^2$ 乘两端格误差的和。所有边均离孔至少 $c h_0$，按切向单位箱计上确界求和为 $O(L/h_0)$。每箱 $\sum l_e|d_{e,x}|\le C T_0$，由切向截力积分并用 $|d_{e,x}|>\sqrt3/2$。这给出 (4) 第一行的第二项。

## 3. 低处坏边的投影

在 $z\ge c_3 a^2$，$c_3>0$ 是稍后选的小常数，按两个坐标的单位箱计，含例外边的箱各至多 $C L/a^2$ 个，故边数至多 $C L^2/a^4$。取穿每条非水平边的一条横截线，得 (4) 末项中这部分的上界
$$
                      \frac{C L^2}{m b a^4} Z_{u'} .
$$
系数至多 $C L^2 m^{-\zeta}$。

剩下的边按中点图高分到 $[H/2,H]$，$H$ 从 $c h_0$ 的固定倍到至多 $2c_3a^2$，按二进变动。各边通向略大横窗，按 $2H$ 和 $\mathcal R_{u'}$ 的横向位置应用 TiltedArea (2)，$H\gtrsim h_0$，取 $c_3$ 充分小即可。所需横窗倍数只依赖前定常数。记本层边为 $\mathcal D_H$。物理长度下，这些边分别在 $y$ 轴和 [TiltedArea (1)](TiltedArea.md) 的两种斜坐标轴上的投影并长至多 $C L/H$。这是对**每个投影轴**分别使用 ChainBlocks (3) 的单位箱论证，任一单位方向均可用，因为该文 (4) 在每个半径 $r$ 上的球重叠至多 $C r$，方向变动不影响常数。非单位协向量的长度介于一和二之间。每条例外边碰到的箱在定宽缓冲内都见到格误差至少 $1/100$。

由 $y$ 截力及 TiltedArea (7) 分别有
$$
  \sum_{\mathcal D_H}l_e d_{e,y}^2\le C(L/H) Z_{u'},\qquad
  \sum_{\mathcal D_H}l_e\le C\frac{L}{H a^2}
         \left[M\left(\frac{H^2}{a}+\frac1{m a}\right)+m^{-N}Y\right].
                                                                    \tag{5}
$$
$N$ 可预先增大任意固定量。Cauchy 后再对 $O(L)$ 级相加，这部分给 (4) 末项的上界为
$$
 \frac{C L^2}{m b a}\sqrt{ Z_{u'}
              \left(\frac M a+\frac{M}{m a h_0^2}
                                      +\frac{m^{-N}Y}{h_0^2}\right)} .
                                                                    \tag{6}
$$
这里不出现 $(mH)^{1/2}$，因为两个投影积分都只用例外边的投影并。$m h_0^2\ge m^{2\zeta}$，而
$$
          \frac{L^4}{m^2 b^3 a^5}
             \le L^4 m^{-1/6-3\zeta}.
$$
因此 (6) 用 Young 不等式至多为 $m^{-\zeta/2} Z_{u'}+C M b a^2+C_N m^{-N}Y$，预先提高式内的 $N$。这样 (4) 中所有 $Z_{u'}$ 的系数总和为 $O(m^{-\zeta/2})$。将 $[0,1]$ 等分为充分多的固定份，每一份的常数可依赖份数，末端用 $Z_1\le C Y$。吸收任意负幂项同 §2，得 (2)。$\square$

**适用限制。** (2) 付的是一个短截段的法向力。如果沿同一高度把 $a/b$ 段全加回来，体力项又会增大为 $O(M a^3)$。用它改进有符号功需要把大位移或例外线的预算在各段之间分配。

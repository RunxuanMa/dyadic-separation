# 在大块例外列上取常数的短截力测试

在 [OffsetCuts](OffsetCuts.md) 中，横向截断过渡区内，靠孔一侧的少数例外可用两族斜测度控制。远孔一侧原来按例外行列的直积计费。现在按影响尺度分成两类。小尺度的坏点有较好的计数，大尺度的坏点可以让截断函数在它们的列上保持常数。代价是二阶导数增大。

## 1. 目标尺度

沿用 OffsetCuts §1，四个斜切点，$Y=1,\ d\le D_0$，记 $L=\log(2m)$。固定
$$
  \nu=165/1000,\quad \lambda=10/1000,\quad
  \zeta=\eta=1/1000,\quad z_0=335/1000,\qquad M\le C m^{-\nu}.
$$
这里 $\lambda$ 是指数，$\lambda_y$ 仍是法向截力测度。取
$$
        m^{-z_0}\le r\le m^{-\zeta},\quad |v|\le C_0\sqrt r,
        \qquad H_*=\max(r^{4/3},v^2),\qquad P_*=m^{\lambda-\nu}r^2 .
$$

**定理 1**　有固定 $c>0$，使
$$
    \boxed{\qquad
       \sup_{-c H_*\le y\le C_0 r}
                 \lambda_y\{|x-v|\le C_0 r\}\le C P_* .
       \qquad}                                                     \tag{1}
$$
$C_0$ 可为任意固定大于一的常数，均只取避开站点的截线。$\nu<1/6$ 是后文在 [FirstClean](FirstClean.md) 开窗内所需的方向。这里的力可以带真实得分体力。

## 2. 截断函数

给定宽度可比于 $w$ 的一个横向过渡区间。在离孔至少 $c'\delta$ 处，考虑有一端点距公共参考格超过 $1/100$ 的接触，$c'$ 固定。假设
$$
                m w\delta\ge m^{1/10},\qquad m\delta\ge m^{1/10}.
$$
位置参数仍是单位方形长度，导数及所有格计数均用物理单位。存在从一单调过渡到零（也可反向）的光滑函数 $\phi$，有
$$
  |\phi'|\le \frac C{mw},\qquad
  |\phi''|\le\frac{C N}{(mw)^2},\qquad
       N=1+\frac{m^\eta}{m w\delta^2},                            \tag{2}
$$
且除至多 $C m^{-\eta/2}m w$ 条上述接触外，$\phi$ 在每条上述接触的整个横投影连一格缓冲上为常数。

**证明。** 用 [ChainBlocks (4)](ChainBlocks.md) 的圆盘及质量，旋转坐标仍成立。对每个所计误差点，某个二进尺度 $s$ 的半径 $C s$ 球有质量 $\ge c s/L$，所用测度总质量 $O(1/\delta)$。在每个尺度内取极大不交子族并固定倍扩大，则至多有 $C L/(s\delta)$ 个盘。半径固定增宽无妨。取
$$
                         T=m^{-3\eta/4}m w\delta .
$$
所有 $s<T$ 的盘中接触数按分离及有界接触度至多 $C L T/\delta\le C m^{-\eta/2}m w$。所有 $s\ge T$ 的盘投影连十格缓冲的并至多有 $C L/(T\delta)$ 个区间，个数为 $O(N)$，总长至多 $C L^2/\delta=o(mw)$。

把过渡区等分为 $\lceil C_1 N\rceil$ 格，去掉与这些闭区间相交的格。取 $C_1$ 足够大，至少余下一半。每个余格内放一份相同形状的非负光滑导数，支撑在中间一半，积分同值，总积分一。故导数的模长至多为 $C/(mw)$，再微分至多多出因子 $C N/(mw)$。取积分即得所求函数。$\square$

### 在截断高度测试中的费用

用 [ClampedCuts (3)–(5)](ClampedCuts.md) 同样的实际截线和格排修正。设所用边全在扩大块内，每条水平截线的法向力上界为 $Z'$。切向截力有固定上界，由 [TangentCuts §1](TangentCuts.md)。用 (2) 代入时，原来绝对值中有二阶导数的各项都多乘 $N$。对于图高至少 $c'\delta$ 的过渡区例外边，原来逐边的 $C l_e|d_{e,y}|/(mw)$ 只需付
$$
                           C m^{-\eta/2} Z'.                       \tag{3}
$$
确实在常数区，$\Delta\phi$ 和端点 $\phi'$ 都为零，余下每条非水平边在穿过它的截线上至多付 $C Z'/(mw)$。图高与距离只差固定因子。若下部图高仅达 $h_0\le\delta$，还须对 $c''h_0$ 到 $c'\delta$ 的例外边单独付费。**全部**近横边的二阶导数误差届时以最低距离 $c''h_0$ 一次结算，不对大盘作二阶费用的额外节省。由 ChainBlocks (3) 的列和及切向截力界，此项至多 $C L N/((mw)^2 h_0)$。两条截线上的整步替换费至多 $C N Z'/(mw)^2$。这里仅在横向过渡区需要距离余量。

## 3. 起始高度附近

仍取 $v\ge0$。先证 (1) 的高度范围 $|y|\le c H_*$，并留出供向上传递用的横向宽度。

### 同心

若 $v\le 2r^{2/3}$，取 $a=r^{2/3}$。按 [NarrowStress §2](NarrowStress.md) 的同心证明，先用 [TiltedArea (8)](TiltedArea.md) 作起始线，再对横宽 $\asymp a$、高度 $\asymp a^2$ 的嵌套矩形作截断高度测试。$ma^4=m r^{8/3}$ 有固定幂增长，故 $1/(ma)=o(a^3)$，起始截力为 $O(Ma^3+m^{-5})$。横向过渡区图高至少 $c'a^2$，取 $w=a,\ \delta=h_0=a^2$。在 §2 中可用
$$
              N=1+\frac{m^\eta}{m a^5}.
$$
嵌套中各相邻尺度之差均为固定比例。陡接触即 $|d_{e,y}|\ge1/2$ 的边仍用高度积分，迭代系数和切向费用分别为
$$
  C\left(a+m^{-\eta/2}+\frac N{(m a)^2}\right),\qquad
  \frac{C L N}{m^2 a^4}
     \le C L\left(\frac1{m^2 r^{8/3}}+
                       \frac{m^{-3+\eta}}{r^6}\right).            \tag{4}
$$
系数按固定幂趋零，右端为 $o(P_*)$。由局部粗界 $O(1)$ 按 ClampedCuts §4 固定次迭代即可，覆盖 $|x-v|\le a$。可先用固定倍放大的 $a$，再取 $c$ 小。
### 偏心

若 $v>2r^{2/3}$，取
$$
          a=v,\qquad b=c_0\min(a,m^\lambda r^2/a^2),
                         \qquad h_0=a b.
$$
$c_0>0$ 按 NarrowStress §2 取小。在该文的 $\mathcal R_u$ 间作同一嵌套，目标为 $|x-v|\le b,\ |y|\le c a^2$。边界线的起始项及体力仍为 $O(M b a^2+m^{-5})=O(P_*)$，因为
$$
       b\gtrsim r^2/a^2,\qquad m b a^3\gtrsim m r^{8/3},
       \qquad a^2/b\le C(a+m^{-\lambda}).
$$
这保证了 TiltedArea (6) 的输入 $d/(ma)\ll h_0$ 和输出余项 $1/(ma)\ll b a^2$。仍是先取图高变化常数，再取 $c_0$ 小。

在上部 $z\ge c' a^2$ 用 §2，$w=b,\ \delta=a^2$，故 $m w\delta\gtrsim m r^2$。两条过渡区间独立处理。导数费用和迭代系数为
$$
       \frac{C L N}{m^2 a b^3},\qquad
       C\left(\frac{a^2}b+m^{-\eta/2}+\frac N{(m b)^2}\right),
       \qquad N=1+\frac{m^\eta}{m b a^4}.                         \tag{5}
$$
与 (4) 同样，系数有固定幂节省，因 $b\gtrsim r$ 且 $b a^4\gtrsim r^{10/3}$。若 $b=c_0 a$，费用按 (4) 支付。否则代入 $b=c_0 m^\lambda r^2/a^2,\ a\le C_0\sqrt r$，费用至多
$$
        C L\left(m^{-2-3\lambda}r^{-7/2}
                 +m^{-3+\eta-4\lambda}r^{-13/2}\right)=o(P_*) .    \tag{6}
$$

在下部 $c''h_0\le z<c'a^2$，用 NarrowStress (5)–(6) 的两斜一正投影并长，(2) 中一阶导数上界不变。下部费用至多
$$
       \frac{C L^2}{m b a}\sqrt{Z'\left[
                \frac M a\left(1+\frac1{m h_0^2}\right)
                    +\frac{m^{-N_0}}{h_0^2}\right]} .              \tag{7}
$$
这里 $N_0$ 可任意取大。$c'$ 可按该文取小。注意此处不能假定 $m h_0^2$ 一定有正幂增长。直接用
$$
       \frac{L^4}{m^2 b^3 a^5}\left(1+\frac1{m h_0^2}\right)
            \le\frac{C L^4}{m^2 r^{11/2}}
                        \left(1+\frac1{m r^3}\right)
                = O(m^{-1/8}).
$$
于是 (7) 由 Young 不等式至多 $m^{-1/20} Z'+C M b a^2+O(m^{-5})$。合并各项与局部粗界，固定次迭代即得所需上界。低处使用的只有对 $\phi'$ 的一阶估计，二阶误差已按 $h_0$ 计在 (5)。

## 4. 从起始段上升

从 $h=c H_*$ 开始，令 $H=2^i h$，每次从 $[H/2,H]$ 传至 $[H,2H]$，最后覆盖 $C_0r$。可令 $c$ 足够小使至少有一级。取各级宽度
$$
                   W=L^4 r (r/H)^{9/10}.
$$
第一级在同心情形 $W\le C L^4 r^{7/10}=o(r^{2/3})$。偏心情形
$$
      W/a\le C L^4 r^{1/30},\qquad
      W a^2/r^2\le C L^4(a^2/r)^{1/10}=O(L^4).
$$
故 $W=o(b)$。上一级若已知 $|x-v|\le W_{\rm prev}$ 的传入界，本级允许用 $3W/2$，因 $W_{\rm prev}/W=2^{9/10}$。末级 $W\gtrsim L^4 r$ 覆盖所有目标位置。

说明传入系数为何可保持。设 $A$ 为传入范围（包括所需加宽）上的截力上界。取 $J=\lceil 20 L\rceil$，令 $Z_j$ 是 $[H,2H+10j/\ell]$、$|x-v|\le (1+j/(2J))W$ 的截力上确界，$0\le j\le J$。用一条高度在 $[.8H,.9H]$ 的传入截线，从第 $j$ 到第 $j+1$ 个矩形作 ClampedCuts 测试，$0\le j<J$。两侧过渡区留在横界之间的中间一半，$w=W/(4J)$，$\delta=h_0=H$。所有有关边离孔至少 $c'H$，由支撑半平面。$m w H\gtrsim m r^{61/30}$，$mH\gtrsim m r^{4/3}$，满足 §2。适当增大固定常数有
$$
 \begin{split}
     Z_j&\le A+C\left(M H W+\frac{L N}{m^2 w^2 H}\right)
                        +\theta\,\max(A,Z_{j+1}),\\
     \theta&=C\left(\frac H w+m^{-\eta/2}
                                   +\frac N{(mw)^2}\right),
     \qquad N=1+\frac{m^\eta}{m w H^2}.
 \end{split}                                                       \tag{8}
$$
确实 $\phi=1$ 于目标截段，$0\le\phi\le1$ 于传入段，故前项系数一。过渡区斜边由高度积分，近水平边用 (2)–(3)，体力用范围 $O(W H)$。各边整步加宽在 $Z_{j+1}$ 和传入范围之内。这里用紧支撑函数，未给截力上确界作指数加权。

有 $H/w=O(L^{-3})$，$N/(mw)^2$ 按固定幂趋零。于是 $\theta\le1/2$ 且各级 $\theta$ 和有界。对 $\max(A,Z_j)$ 向内迭代，用 $Z_J\le C$，传出值至多
$$
     (1+2\theta)A+
         C\left(M H W+\frac{L N}{m^2 w^2 H}\right)+O(m^{-5}).
$$
所有级别 $\sum H W\le C L^4 r^2$。最后核算二阶误差，用 $c r^{4/3}\le H\le C_0 r$，
$$
      \frac{L N}{m^2 w^2 H}
            \le C L\left(m^{-2}r^{-3}
                             +m^{-3+\eta}r^{-31/5}\right)
            =o(P_*/L).
$$
第一项在高端最大，第二项在低端最大。传入系数的乘积有界，故得 (1)。$\square$

**尺度限制。** (3) 要求 $mw\delta$ 充分大。若在偏心起始带上把 $\delta$ 一律换成 $a b$，则二阶导数损失随 $b$ 的减小而增大，对最小尺度不足。这里仅在较高位置把测试函数拉平。

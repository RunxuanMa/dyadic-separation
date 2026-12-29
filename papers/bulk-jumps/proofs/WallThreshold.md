# 首单位损失和上墙反力的六分之一次幂门槛

把 [MarkedWork](MarkedWork.md) 的排测试代入 [FirstUnit](FirstUnit.md)。由于局部满接触排现在同时取到精确高度，压力估计中乘上墙力的系数降到 $m^{1+\epsilon}$。这使必需的大上墙力门槛可取到 [ShiftWindow](ShiftWindow.md) 平均窗宽指数以前的任意固定幂。

## 1. 压力和连续损失

用 FirstUnit §1 的记号及假设，$g\asymp m^{-1}$、$\sigma\asymp m^{-2}$，固定充分小的正孔面积紧带，$d\le D_0$，$D_0$ 为任意固定常数。按密墙水平定向。

**定理 1**　任意 $\epsilon>0$，对真实全局最优者及其任一非负平衡，不附加力偶，有
$$
      \boxed{\qquad
            B_x\le C_{\epsilon,D_0}m^\epsilon
                         (m^{37/32}M+m Y).
      \qquad}                                                      \tag{1}
$$
允许闭值或右迹。对正则点的真实得分平衡，
$$
         p=-tF'_n(t)/n^2
            \le C_{\epsilon,D_0}m^\epsilon
                          (m^{37/32}+m B_y) .                      \tag{2}
$$
(1) 也允许 $M=0$，此特例另有 [FacePressure](FacePressure.md) 的对数界。

**推论 2**　再取 $c_0\le mg\le .51$，在 ShiftWindow 的整带点数 $B_m$ 上，给定 $0<\eta<1/6$，令
$$
       s=\eta/100,\qquad \gamma=1/6-s,\qquad
          0<\beta\le\min\{.001,(1-6\gamma)/10\}.
$$
对该文开子窗 $I'_n$，
$$
 \boxed{\quad
 \frac1{|B_m|}\sum_{n\in B_m}\frac1n
       \int_{\substack{t\in I'_n\ {\rm regular},\ d\le D_0\\
                       B_y\le m^{1/6-\eta}}}
                           -F'_n(t)\,dt
                       \le C_{\eta,\beta,D_0}m^{-2s}.
        \quad}                                                     \tag{3}
$$
可将条件理解为存在一个符合的正则最优者及真实得分平衡。还可在这些点取任意可测选择。

特别地对任意固定 $B>0$，除 $O_{\eta,\beta,B}(m^{2-s})$ 个点数外，若 $I'_n$ 没有真跳，从左端右迹起的前 $B$ 个归一化损失单位中至少 $B-O_{\eta,\beta,B}(m^{-s})$ 个单位满足下述同时结论。正则点上每一个全局最优者、每一个允许的格轴选择和每一个实际得分平衡均有
$$
                            B_y>m^{1/6-\eta}.                     \tag{4}
$$
这些都是按损失积分的陈述，不是按间距长度给出的比例。

## 2. 代入各层

重用 FirstUnit §§2–5，固定 $\lambda=11/96$。记 $P_*=X/m^2$。从高度分组、整宽好层、最内层内口到 FirstUnit (4) 均不变。中间层参数仍为
$$
   a=m^{-z},\qquad b=m^{-z-u},\qquad
   u=\begin{cases}
       z/2 & 0\le z\le 1/16,\\
       3/32-z & 1/16\le z\le 3/32,\\
       0 & 3/32\le z\le 11/96 .
      \end{cases}
$$
实际只用 $z\ge\zeta>0$，$\zeta$ 可任意小。横宽 $U\asymp mb$，排数上界 $R\asymp ma^2$，故 $R\le U/10$。局部 $A\asymp m^{-1}a^{-4}$，每层的块数 $O(m^u)$。保留原来的截力加体力界
$$
        \mathcal Z=C_\zeta (M b a^2+L b^{-4}P_*+m^{-6}Y).
$$
所有直接乘 $\mathcal Z$ 的系数 $\mathcal D$ 原样保留，特别有
$$
             \mathcal D b a^2\le C m^{-27/32},\qquad
             \mathcal D b^{-4}\le C m^{-1/20}                       \tag{5}
$$
如 FirstUnit (11)，暂略该文约定的 $m^{3\kappa}$，$\kappa=\zeta/10$。

对其余两项仍用 FirstUnit (8) 的形式
$$
               C_\zeta\sqrt{\mathcal L Y\mathcal Z}
                       +C_\zeta\sqrt{\mathcal P Y P_*}.
$$
只改水平功一步。外段 $z\le1/16$ 用 MarkedWork 的 SlidingPorts 版本，其余用 MarkedWork (2)。两个版本给同一对根号。每块第一个根号内为 $C\sigma R Y T_i\mathcal Z$，$T_i=B_i A+Q_i$。先对块取 Cauchy，块数只乘一次。第二个根号内为 $C\sigma R Y A^2 m^2 P_*/U$，用全局 $X$ 估计时块数需要平方。故按 FirstUnit (7)，除上述缓慢因子外可取
$$
 \begin{split}
    \mathcal L&=m^{-2+4z+u}
          &&\text{来自 }m^u \sigma R \sum_i T_i,\quad
                                \sum_i T_i=O_\zeta(m^\kappa m^{-1+6z}),\\
    \mathcal P&=m^{-2+7z+3u}
          &&\text{来自 }m^{2u}\sigma R A^2m^2/U.
 \end{split}
$$
于是
$$
       \mathcal L b a^2=m^{-2+z}\le m^{-2+\lambda},\qquad
       \mathcal L b^{-4}+\mathcal P\le 2m^{-2+8\lambda}.            \tag{6}
$$
确实 $8z+5u,\ 7z+3u$ 都在三个区间内非减，最后区间 $u=0$。

合并原内层估计、(5) 和 (6)，如 FirstUnit §5 吸收线性小项，用 Young 不等式吸收含 $P_*$ 的平方根，余下
$$
  P_*\le C_\zeta m^{10\zeta}
       \left[
            m^{-27/32} M + (m^{-1}+m^{-2+8\lambda})Y
                  +m^{-1+\lambda/2}\sqrt{YM}
       \right] .
$$
这里 $-1/2-3\lambda=-27/32$，$O(Y/m)$ 包括未计入最短链最小流的全部接触。最后根号按 $M$ 项配方，增加的 $Y$ 次幂是
$$
         -2+\lambda+27/32=-25/24<-1,\qquad
                         -2+8\lambda=-13/12<-1.
$$
乘 $m^2$ 并取 $10\zeta<\epsilon$ 证明 (1)。真实体力满足 $F+M\le C$，正则点的恒等式 $p=B_x+B_y-F_n/n^2$ 对任一平衡成立，见 FirstUnit §1。这证明 (2)。$\square$

## 3. 积分及两端

在 (2) 中取 $\epsilon=s$。$1/6-5/32=1/96>4s$，且 $\eta\ge4s$，故 (3) 所计各点有 $p\le C m^{7/6-3s}$。用
$$
            -\frac1n\frac{d}{dE}F_n(t_m(E))
                       =\frac{ng^2}{2\ell}\,p\le C p/m
$$
及 ShiftWindow 的平均能量窗宽 $O(m^{-1/6+s})$，即得 (3)。存在性条件每个 $n$ 下由半代数投影可测，也可以直接对包含它的上述 $p$ 的次水平集积分。

取 $B$ 固定。每个 $I'_n=(t_m(u'),t_m(v'))$ 严格包含于相应 WindowSum 开窗内，从 $F_n(t_m(u')+)$ 到 $F_n(t_m(v'))$ 的损失除以 $n$ 至少为 $m^\beta/2-O(1)$。在 $I'_n$ 无跳时，用这两个值补端后连续，前 $B$ 单位都在某个固定 $D_0$ 以内，见 [PowerWindow §2](PowerWindow.md)。只有开区间内正则部分的积分计入这些单位。对 (3) 用 Markov 即得例外点数界及 (4)。即使在任一子窗端点本身有跳，也没有将该点的跳幅纳入。$\square$

**尚余的可能。** (3) 对存在真跳的窗中符合条件的连续损失也成立。它没有给出 $B_y>m^{1/6-\eta}$ 上的积分上界，不能排除所有下降仍然连续。

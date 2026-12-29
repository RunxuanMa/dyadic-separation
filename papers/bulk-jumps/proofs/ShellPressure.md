# 在孔尖周围分层估计实际压力

[ClampedCuts](ClampedCuts.md) 减少了竖力界中水平压力的系数。这里对孔尖外的配对端口使用 [SlidingPorts](SlidingPorts.md)，分层利用竖力随半径的衰减。结论仍包括上墙反力。

## 1. 结论

取 [PowerPressure §1](PowerPressure.md) 的假设和记号。特别地，$g\asymp m^{-1}$，$\sigma\asymp m^{-2}$，固定正孔，全局最优者，$d\le\ell^{\epsilon_*}$，$\epsilon_*<1/40$，使用实际非负平衡。记
$$
    X=B_x+F,\quad Y=B_y+F,\quad M=m^2\max |f_i|,\quad
              P_*=X/m^2,\quad a_{\min}=m^{-1/12}d^{1/4}.
$$

**定理 1**　对每个固定 $\epsilon>0$ 有
$$
 \boxed{\quad B_x\le C_\epsilon m^\epsilon
       \big(m d^2Y+m^{5/4}d^{5/4}M
              +m^{6/5}d^{11/10}Y^{3/10}M^{7/10}\big).\quad}        \tag{1}
$$
更确切地，固定 $0<\zeta<1/1000$。对
$a_{\min}\le a_0\le m^{-\zeta}$，有
$$
 P_*\le C_\zeta m^{10\zeta}
     \left(\frac{d^2}{m}Y+\sqrt{\frac dm}\,a_0^3 M
                        +\frac{d^{3/2}}{m a_0^2}\sqrt{YM}\right).  \tag{2}
$$
对正则点的实际得分压力 $p=-t F'_n(t)/n^2$，(1) 右端可取 $Y=1+B_y,\ M=1$。有界亏损且 $B_y=O(1)$ 时给出 $p\le C_\epsilon m^{5/4+\epsilon}$。

从 (2) 到 (1)，取
$$
                   a_0=\left(\frac{d^2Y}{m M}\right)^{1/10}
$$
截入所给区间。超出上限时有 $M\le d^2 Y/(m a_0^{10})$，故第二、三项均至多 $d^{5/2}Y/(m^{3/2}a_0^7)$。低于下限时第三项至多第二项。$M=0$ 取上限，$Y=0$ 用 IntegerPaths (2)。选 $20\zeta<\epsilon$ 即得。正则压力再用 $p=B_x+B_y-F_n/n^2$ 和得分体力界。

## 2. 区域和尺度

取 $\eta=\zeta/4,\ L=\log(2m),\ l=\log(2L)$，记
$$
   H_*=m^{-4/7}(dL)^{1/7},\qquad W=\sqrt{dLl/m}.
$$
从 $a_0$ 起依次加倍得 $a_i=2^i a_0$，最后一个不超过 $m^{-\zeta}$ 的下标为 $J$，所以 $m^{-\zeta}/2<a_J\le m^{-\zeta}$。取 $4\rho_i=\lambda a_i^2$，$\lambda$ 固定充分小，$\chi_i$ 为 [ExteriorMesh §1](ExteriorMesh.md) 中对应于 $a_i$ 的截断。仍用当前孔的 $w=\pm D$。对任一层简写 $a=a_i,\ \rho=\rho_i$。由 ClampedCuts (2) 有
$$
        Z(a,\rho)+Ma^3\le C_\zeta\big(
                   Ma^3+dL a^{-4}P_*+m^{-4}Y\big)=:\mathcal Z(a).
                                                                    \tag{3}
$$
因 $\sqrt{d/(ma)}=o(a^3)$，且 $m H_*^2\le a$。$Z(a,\rho)$ 是 $||w|-D|\le4\rho$ 内各条横截线上 $|\xi|\le4a$ 的竖力上确界。

余量 $c a^2$ 处用 [MovingDisks (1)](MovingDisks.md) 和 [RowIslands (5)](RowIslands.md)，取
$$
       A=C_\zeta\frac d{m a^4},\qquad B=C_\zeta\frac{d m^\eta}{a^2},
       \qquad Q\le C_\zeta\frac{d^2 L}{m a^6}.                    \tag{4}
$$
第三式是盘外全部实际格邻平方差和。RowIslands 中此步只需 MovingDisks 假设。为明确范围，取 $\delta=c a^2,\ \beta=1/2$ 时满足其假设，用该文 (3) 的一阶和乘 $2A$。本篇所需的内矩形远离实墙，无须改动投影。另在外框处只用前两式。

上尖和下尖分别处理。以下讲上尖，按共同通道高度 $w_P=w(z_P)$ 将 $|w_P-D|\le\rho_J$ 中的链分组。第一组为 $|w_P-D|\le\rho_0$，其余第 $i$ 组为
$$
                 \rho_{i-1}<w_P-D\le\rho_i,\qquad 1\le i\le J .
$$
孔内排除给 $w_P-D\ge-C(1+\sqrt d)/m>-\rho_0$。各组内相邻链也是全部链中相邻的。无论空组或单条链均按同一规则，只有实际存在的首末口需要支付。下尖可反射参考格与坐标。反射后按从下到上的方向重新定义 $V_P$，分量变号，端口顺序同时反过来。

## 3. 最外、最内和实际体力

在最外高度 $||w_P|-D|>\rho_J$，使用 [PowerPressure §3 (6)](PowerPressure.md) 的分组估计。其余各组用该文 (7) 的竖平衡测试，每组至多两个未配对口，所有最外横段 $1-\chi_J$ 用 ExteriorMesh (1)。对于第一组中稍后整宽计费的层，在此先略过其两口。ExteriorMesh 可取各组所有剩余配对的并，$O(L)$ 个单口也可逐一用该文 (4)。最外高度及横段的总费用至多
$$
       C_\zeta m^{7\zeta}d^2 Y/m+o(P_*) .                          \tag{5}
$$
事实上 $r=1/A$ 在 $a_J$ 处满足 $B=o(r),\ rL=o(m\rho_J)$，$\sqrt{\sigma B}=O(A)$，$m\rho_J A=O(B)$，$B\gg L$。另有 $m A^4 X=O_\zeta(d^4 m^{-1+16\zeta}P_*)=o(P_*)$。

第一组中使用 [ChainTransport §§3–4](ChainTransport.md) 的分类。未丢弃好层在整宽用该文 (11)。这里可直接用基准格 $(i/2,\alpha j)$ 的位移测试开部。实际上该文 §5 的局部标号相对 $z_P$ 起算，加回 $z_P-\alpha j_P=O(H_*)$ 即得。好层选取的常数充分小时最近格标号仍唯一，端排竖移正是 $V_P,V_{Q'}$，两端横移至多 $\sigma$，故每层除体力外只付 $C\sigma Y$。开部所遇的竖墙项非正。所有这些层的非体力费用合计 $O(Y/m)$。

以下验证**链上体力及整宽好层开部体力**的费用，以免将 $H_*$ 乘整个第一组的宽带质量。对第一组 $|\xi|\ge a_0$ 部分用 [ChainBlocks (3)](ChainBlocks.md)，按单位列对最近格误差的上确界求和，得 $O(dL/a_0^2)$。每列至多 $C m\rho_0$ 个实际点，故体力费用至多 $C M dL/m$。其余各组的链体力可逐组同样估计，此时整宽都有离孔余量 $c a_i^2$，每列至多 $C m\rho_i$ 个点，合计 $C M d L^2/m$。

第一组 $|\xi|\le a_0$ 部分，链上直接付 $C M H_* a_0^3$。整宽好层的开部用 ChainTransport (8) 的改进版，见 [PortPressure §2](PortPressure.md)。在横长 $h$ 至 $2h$ 的小段上，$h$ 为向上取整的层距，费用为
$C M(h^2 H_*+h\lambda_I)/m^2$，$\lambda_I$ 是扩大段费用。平移还原仅加 $O(h^2 H_*)$ 的位移和。$h\le C m\rho_0$，故每层所需小段至多 $C m a_0/h$ 个，该层扩大段费用和至多 $C N$。用 $\sum h\le C m\rho_0$ 和 $\sum hN\le C m d$，开部合计至多 $C M(H_*a_0^3+d/m)$。这些体力与上段合计的界为
$$
                  C M(H_*a_0^3+d L^2/m).                         \tag{6}
$$

第一组中剩余各层的 $\chi_0$ 部分，未丢弃坏层用 [SignedPorts (2)](SignedPorts.md)，丢弃层及未配对口用 $C H_* Z(a_0,\rho_0)$ 逐口计。由 $(\sqrt d+L)H_*=o(W)$ 和 $W H_*=o(1/m)$，连同 (6) 得
$$
            C W\mathcal Z(a_0)+C Y/m.                            \tag{7}
$$
这里 $d L^2/m=o(W a_0^3)$。用 (3) 时 $W d L a_0^{-4}=o(1)$，故 (7) 中含 $P_*$ 的部分可吸收。

## 4. 中间各层的端口

对每个 $1\le i\le J$ 计两种部分。

* 第 $i$ 组的全部口乘 $\chi_i$。整个配对高度区间都比上尖至少高 $\rho_{i-1}-O(1/m)$，因而整宽有余量 $c a_i^2$。
* 前面第 $0,\ldots,i-1$ 组尚需分割的各口乘 $\chi_i-\chi_{i-1}$。此时 $|\xi|\ge a_i/2$，由正曲率及 $\lambda$ 的选取有同一余量。

这两项都包括对应的未配对口。对固定组求和正好得到所缺部分，没有计入已整宽支付的层。对每一种，在支撑上作有限个非负 Lipschitz 函数分割，使每项能用 SlidingPorts (1)。具体地可取 $U=c_1 m a_i$，$c_1$ 是充分小的固定常数，用步长 $U/4$ 的折线帽分割，截断斜率 $O(1/U)$。工作区向两侧最多多出 $8U+O(1)$，竖向取所计端排的最小至最大排号及定宽缓冲，排数 $R\le C m a_i^2\le U$。整工作区包含在 $|\xi|\le4a_i,\ |w-D|\le4\rho_i$ 内，有上述余量的固定正倍数。各区体力模之和不超过 $C M a_i^3$。若 $O(L)$ 个单口多于某块内实际删排数，仍用 (4) 中的 $B\gg L$。还有
$$
    \frac{A^2}{U\sigma}\le C_\zeta\frac{d^2}{m a_i^9}=o(1),
       \qquad \sigma B\le C A^2,\qquad B=o(U).
$$
可见 (1) 所需的横截线、匹配及各尺度条件均满足。

写 $a=a_i$。由 SlidingPorts (1)，$BA+Q\le C_\zeta m^\eta d^2/(m a^6)$，$1+UA\le C_\zeta d/a^3$。本层两种合计至多
$$
 C_\zeta\left(
      \frac{m^\eta d^2}{m a^6}\mathcal Z(a)
       +\sqrt{\frac{m^\eta d^3}{m^2 a^7}Y\mathcal Z(a)}
       +\sqrt{\frac{d^2}{m^2 a^7}Y P_*}\right).                    \tag{8}
$$
注意最后根号中 $X=m^2P_*$，而 $\sigma R=O(a^2/m)$。没有将整段横向压力在每对开层中各付一次。

## 5. 合并和指数检查

代 (3) 入 (8)。第一项含 $P_*$ 的系数至多
$$
        C_\zeta m^\eta L\,d^3/(m a_{\min}^{10})
          = C_\zeta m^{-1/6+\eta} L\, d^{1/2}=o(1/L).
$$
两个根号中涉及 $Y P_*$ 的系数合计至多 $C_\zeta m^\eta L\,d^4/(m^2 a_{\min}^{11})$。对 $O(L)$ 层求和后，用 Young 不等式吸收任意固定小倍数的 $P_*$，余项至多
$$
     C_\zeta m^\eta L^3\,m^{-13/12}d^{5/4}Y=o(Yd^2/m).
$$
(3) 中的 $m^{-4}Y$ 在 (8) 各层的合计也为 $o(Y/m)$。余下两项的和按几何级数至多
$$
    C_\zeta m^\eta\left(
           \frac{d^2 M}{m a_0^3}
              +\frac{d^{3/2}}{m a_0^2}\sqrt{YM}\right).
$$
其中 $d^2/(m a_0^3)\le\sqrt{d/m}\,a_0^3$，正是 $a_{\min}$ 的取法。

最后由 [IntegerPaths (1)](IntegerPaths.md) 补回 $\sigma(B_x-\sum r_P)\le C Y/m$，$F/m^2\le Y/m^2$。因 $\sigma\asymp m^{-2}$，将 (5)、(7)、(8) 合并，吸收上述小项即得 (2)。$\square$

## 6. 开窗连续损失

取任一能量开窗中的正则可测部分 $U'$，只计 $d\le D_1\le\ell^{\epsilon_*}$。沿用 [PowerPressure (11)](PowerPressure.md) 的记号，设 $Q_{U'}=\int_{U'}(1+B_y)\,dE$，则
$$
 \frac1n\int_{t_m(U')}-F_n'(t)\,dt
     \le C_\epsilon m^\epsilon
        \left(D_1^2 Q_{U'}+
         m^{1/4}D_1^{5/4}|U'|+
         m^{1/5}D_1^{11/10}|U'|^{7/10} Q_{U'}^{3/10}\right).       \tag{9}
$$
由 $ng^2/(2\ell)\asymp1/m$ 及 Hölder 直接得到。实际闭值、右迹和开窗端点的差别在此没有丢失，(9) 只计正则部分。在 [PowerWindow](PowerWindow.md) 的子窗上，即使 $D_1$ 和 $B_y$ 有界，右侧仍允许 $m^{3/20+\epsilon}$ 量级，不能据此推出真跳。

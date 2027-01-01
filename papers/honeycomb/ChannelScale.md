# 三排模型的保留长度与孔的大小

[ChannelClose](ChannelClose.md) 已排除一直开到 $D$ 的通道。这里把近末端的得分估计再保留一个 $D$ 因子。这样，哪怕闭合点趋向末端，局部模型要在正方形里保留固定份额的荷载，所能占据的长度仍有统一的二次方限制。

## 1. 结论和量词

采用 ChannelClose 的第一深窗和实际平衡。固定小的正孔，先取大点数极限。设中央近墙区有正水平接触功，$d$ 是开口长度，$\Delta=D-d>0$。令 $C_A$ 是 [AllWings (2)](../bulk-jumps/proofs/AllWings.md) 中的常数，取
$$
                     C_*=\max\{5600,40000 C_A\}.
$$
**定理 1。** 在上述极限中，
$$
 \boxed{\begin{aligned}
    I_u &\le C_*D\Delta^2,\qquad U(d+)\le 32 C_*D\Delta,\\
    Y_d &\le64 C_*\Lambda\{d\}D\Delta,\qquad
    P_0 \le64 C_*(1+2Gd/s)\Lambda\{d\}D\Delta .
 \end{aligned}}                                                      \tag{1}
$$
这里 $s=\sqrt3$。先取大点数极限，常数对充分小的固定正孔一致到 $C_A$ 所允许的范围。没有把孔径和格距同时送到零。对同一份实际平衡，两翼 $0<x<D$ 中央水平功合计为 $P_{\text{中}}$，还有
$$
 \boxed{\quad
  P_{\text{中}}\le \min\left\{(1+2GD/s)A_0,\quad
            (2GD/\alpha)^{1/3}A_0^{2/3}\right\},\qquad
         A_0=64 C_*D^2,\quad \alpha=s/2 .\quad}                  \tag{1a}
$$
第一项在 $GD$ 有界时给 $O(D^2)$。第二项在 $GD$ 很大时也可用。这个合计不需要假设实际受力排长得像三排模型。

**三排模型。** 用 [ChannelClose (9)](ChannelClose.md) 的参数，$N/m\to l>0$，模型额外高度除以 $g$ 趋于 $r>0$，$mg\to G>0$，$b>0$ 是保留的相对荷载倍数。对从墙起、在 $0<x<D$ 仍保留 [ChannelForce (1)](https://github.com/RunxuanMa/dyadic-separation/blob/62978dba5df68d51938fcd3c8eda972608613be0/papers/bulk-jumps/proofs/ChannelForce.md) 的中排荷载与标记的每个长度 $l$，要求该段实际功也保留。则 $l\le d$，且
$$
 \boxed{\quad bGr^2l(1+rGl/s)\le128C_*\Lambda\{d\}D(D-d)
                               \le128C_* D^2 .\quad}             \tag{2}
$$
如果 $b,G,r$ 有共同正下界，$l=O(D^2)$。因此在允许 $D\downarrow0$ 的极限族中，通道占近墙区的比例 $l/D$ 趋于零。反过来，若 $l\ge cD$，则 $bGr^2=O_c(D)$。两句均使用 $C_A$ 一致的族。对固定 $D$，(2) 不排除更短或载荷更小的通道。常数为便于复核取得宽松，不作具体有限点数的阈值预测。

## 2. 改一下扣宽所用的台阶

要证的核心是对 $0<\omega<D/100$，若 [WingDiamond (2)](../bulk-jumps/proofs/WingDiamond.md) 的 $c=0$ 检验反复通过，则
$$
                          I_u\le 1400 D\omega^2.                  \tag{3}
$$
检验用的目标网与原文完全相同。在目标网上作好该文的横移和竖移改动后，才需按 [SameTransfer §§3–5](../bulk-jumps/proofs/SameTransfer.md) 加上恢复真实宽度用的位移。以下改这个末步，从而只需用孔内的菱形，不需要孔尖展开式的常数。

仍取 $a_*=D_m+\omega,\ a=D_m+\omega/2+O(h)$，$t_0=D_m-10\delta$，$\xi=x-1/2$，$h=1/(2m)$。在 SameTransfer (6) 及 $J,A',N$ 的定义中，代入
$$
        L_2=D_m+\tfrac54\omega,\qquad q_0=D_m-2\omega,\qquad
        10gJ\ \text{换成}\ \tfrac54gJ .
$$
这里 $J$ 是该文支撑在 $q_0\le|w|,\ |\xi|\le L_2-|w|$ 的有号台阶，区别于 ChannelClose 的开口。逐项检查如下。

* 孔关于方形的轴和对角线对称，且凸。在 $(\xi,w)$ 平面内含有顶点 $(0,\pm D_m),(\pm sD_m,0)$ 张成的菱形。于 $|w|=q_0$，孔横半宽至少 $2s\omega>13\omega/4=L_2-q_0$。因此切换的整段带有正的固定余量，连同相邻格位在侵蚀孔 $K^-$ 内。这个余量只需对每个固定 $\omega$ 为正。
* 台阶在上下半的斜边仍按单位斜率扩大或缩小，每个上行斜步 $J$ 非减。在 $|w|\le a_*+O(h)$，台阶所在高度的半宽至少为 $\omega/4-O(h)$。在 $|w|\ge t_0$ 的同区格步上，$A'$ 改变时斜步的 $J$ 严格增加。跨 $t_0$ 或 $-t_0$ 用 $2\widehat\sigma N$，在 $|w|<t_0$ 的已有横缺口两边各自贴墙。原有分离论证都适用，因为 $g\gg\widehat\sigma$。
* 横步扣宽时，在标量带内有 $|\Delta J|=1$，原归一竖差为 $o_\omega(1)$，故实际平方距离至少
$$
          (1-\widehat\sigma)^2+g^2(5/4-o_\omega(1))^2>1
$$
  因为 $2\widehat\sigma/g^2\le E\le1.31<25/16$。横步不扣宽时横距至少一。两接头的台阶只增加向内余量。其余墙、非邻点及末排预算不变。
* 该台阶与 WingDiamond 改动区域分开。其实 $|\xi|$ 在后者至少为 $.98R>1.96D$，前者至多 $13\omega/4$。外带、卷积和接头只要 $a_*<.03$、相对孔有固定正余量、$a<1.01D$，见 [CapTrace §1](../bulk-jumps/proofs/CapTrace.md)、[CollarScale §§1–3](../bulk-jumps/proofs/CollarScale.md) 和 SameTransfer §§2–3。$D<.0016$，故整个所述 $\omega$ 区间可用。取样误差的常数可以依赖固定的 $D,\omega$，不需统一收敛。原扣宽在 $q_0$ 用的孔尖余量已经换成第一项的菱形余量。

## 3. 得分换算

按 WingDiamond §3 的记号，使用 $dx\,dw$ 及 $B=(1-b_{\rm hole})|\partial_y V_{1-b_{\rm hole}}|$，$b_{\rm hole}$ 为孔面积。两端比较除掉同一正因子 $sG/(\alpha(1-b_{\rm hole}))$。只横改一翼，$c=0$ 时在该翼收回至少 $.07 I_u$。未改的积分比较中，只有上述竖向台阶有非消失误差，见 SameTransfer §5、CollarScale (1)–(2)。为上界允许把孔里的台阶面积也算进去。两端合计，在 $dx\,dw$ 下支撑面积至多
$$
        2\int_{D-2\omega}^{D+\omega}2(D+5\omega/4-w)\,dw
                                      =21\omega^2 .
$$
由 WingDiamond §3 的 $B\le 2s|w|$，这项损失至多
$$
                  \tfrac54\, 2s(1.01D)\,21\omega^2
                                      <92D\omega^2 .
$$
故原点数的得分比较给 $.07 I_u\le92D\omega^2$，得到 (3)。这里所有 $o_\omega(1)$ 都先对固定 $D,\omega$ 取极限后才消去。

## 4. 两种位置合并

若 $2\Delta<D/100$，对任意 $2\Delta<\omega<D/100$，由 ChannelClose §§2–3 不可能反复有反序端点 (5)。否则 $d\le D-\omega/2$。因此 $c=0$ 检验通过，用 (3) 再令 $\omega\downarrow2\Delta$ 得 $I_u\le5600D\Delta^2$。若 $2\Delta\ge D/100$，则 $I_u\le C_A D^3\le40000 C_A D\Delta^2$。由 ChannelClose §4 的 $I_u\ge\Delta U(d+)/32$ 及该文 (3)、(8) 的 $2G/s$ 版本得 (1)。三排模型在所留长度内有正功，故由 CenterWave 有 $l\le d$。代入 ChannelClose (9) 即得 (2)。$\square$

## 5. 两翼合计

只计中央近墙区有功的翼。原翼的 $\Lambda$ 在 $[0,1/2-R]$ 上质量记为 $m_0$，两翼的这两个区间不交，共同取自上墙力归一的中央截面，故 $\sum m_0\le1$。由 (1) 有 $\sum Y_d\le A_0$，也就得 (1a) 第一项。

在各翼正功处令 $z=\sqrt{\pi/(2q_H)}$，$q_H=G c_H$ 是 [LinePower (2)](../bulk-jumps/proofs/LinePower.md) 的水平密度，$c_H$ 是实际标记总质量。按 [ChannelExit §4](ChannelExit.md) 的变差界积分到无力段，$c_H\le m_0/\alpha$。由 LinePower (3)，$0<z<J\le1$，故在正功处
$$
                J\rho-\pi\ \ge\ \frac{z}{J-z}\pi
                           \ \ge\ \frac{\pi^{3/2}}{\sqrt{2q_H}}.
$$
这里 $\rho$ 是截力的长度密度。依 ChannelClose §5，左端是 $DY$ 的长度密度，其余部分非负。两翼积分相加后，用 Hölder 不等式，
$$
 P_{\text{中}}\le
   \left(\sum\int_{\pi>0}\frac{\pi^{3/2}}{\sqrt{2q_H}}\,dx\right)^{2/3}
   \left(\sum\int_0^d 2q_H\,dx\right)^{1/3}
       \le A_0^{2/3}(2GD/\alpha)^{1/3}.
$$
从而有第二项。整个论证对同一构型上同一归一化的两翼求和。不同窗口的最优者各有自己的截力，所以 (1a) 不能跨窗口共用质量一。$\square$

[整数检验](channel_relay.py) 覆盖两处切换、横步变号与常数余量。其范围见 [Checks](Checks.md)。

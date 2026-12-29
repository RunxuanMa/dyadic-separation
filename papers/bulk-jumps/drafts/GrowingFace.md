# 暂存推导，亏损增长时的侧区截力

**历史草案。** 2026-12-29 的[完整版本](../proofs/GrowingFace.md)已将起始截力改用薄带平均。以下保留旧推导，不单独引用。 2026-12-28 收到暂停指令时的思路。已完成的有界亏损自应力结论见 [FacePressure](../proofs/FacePressure.md)，一般平衡的已证估计见 [PortPressure](../proofs/PortPressure.md)。

设 $g\asymp m^{-1}$，$\sigma\asymp m^{-2}$，$d\le\ell^{\epsilon_*}$。沿用 FacePressure §3 的上孔尖和两侧区域。想把侧区的固定整块换成许多可避开例外列的小块。取 [ThinDisks](../proofs/ThinDisks.md) 的 $A=C d/m$，例外圆盘物理半径和 $B=C_\eta d m^\eta$。记 $P_*=(B_x+F)/m^2$。设 $I$ 是起始横弦区间的最大竖力，$F_{\rm loc}$ 为扩大区域中体力范数和。待检验的目标是
$$
            Z(a,\rho)\ \lesssim\ I+F_{\rm loc}+d B P_* .
$$
非负自应力的第一、二项可以用中心面消掉。得分平衡两项仍需估计，不能沿用中心面空弦。

1. 将两侧例外圆盘的横投影各加宽 $c m/B$，总宽除以 $m$ 后可控制为小常数。把 [VerticalCone §4](../proofs/VerticalCone.md) 中横坐标的导数在这些列上置零。用 FacePressure 的嵌套截断，横向参数为 $u$，$u'-u=\Delta\ge m^{-1/2}$，上下截口也留 $c'\Delta$ 的余量。
2. 设 $Z(u)$ 为内区所有横截线的最大竖力，$J(u)$ 为侧区干净列中水平格接触的混合分量绝对值积分。需设计随 $u$ 变化的干净列，使 $J(u')$ 可以支付小块扩大后的误差。拟用 $Z(u)\le I+F_{\rm loc}+C J(u')/\Delta$。
3. 在过渡区按物理尺度 $r=c''\Delta m/B$ 覆盖。每块竖力最大值记为 $Y_i$。用斜向速度锥将它向下估到一条共同底线，另计混合分量和体力。希望由每个高度层内的有界重叠得到
   $$
      \sum_i Y_i\lesssim (B/\Delta)(Z(u')+J(u')+F_{\rm loc}).
   $$
   将 [LocalEnvelope](../proofs/LocalEnvelope.md) 的截断误差按**实际局部水平荷载和**计，合计只用一次全域荷载。用 Cauchy 后拟得
   $$
       J(u)\lesssim
        \sqrt{(dB/\Delta)P_* (Z(u')+J(u')+F_{\rm loc})}
                       +(dB/\Delta)P_* .
   $$
   需检查小块横向扩大、上下端点、截断测试和各层求和。若成立，再对 $Z+J$ 作两级嵌套迭代。
4. 最后才可考虑代回 PortPressure (1)。重要缺口仍是有体力时的 $I,F_{\rm loc}$、孔尖半径缩小的常数以及未归一化上墙反力的积分。未得到新的连续损失分离或真跳下界。

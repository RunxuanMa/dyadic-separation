# 把辅助链的斜率投影代回第一深窗

## 1. 幅度与门槛

采用 [GradedSections 定理 1](GradedSections.md) 的第一深窗量词。取固定正小孔，$mg\to G\in(0,\infty)$，起始相对亏损趋零的任一列闭值全局最优者。按上墙力归一实际非负平衡，$M=m^2\max |f_i|$，体力为得分梯度除以 $n^2$ 的非负倍数。对零体力非负自应力也适用。任取 [ThroughLevels §1](ThroughLevels.md) 的真实竖向路径分解，两口向上读数为 $a,b$。

**定理 1。** 任意固定两口 $R<d_\pm<T$，若
$$
              M=O(m^{-\nu}),\qquad \nu>9/16 ,
$$
则 $\int(a-b)_+\,d\mathfrak p=o(1)$。因此原上墙力 $B_y^{\rm orig}\ge c m^\nu$ 即够，$c>0$ 固定。

这次不用 [TurningPorts (5)](TurningPorts.md) 的整体上界。其中的第一、二类分组要更换。只对少数较厚或缺陷较多的层用该文 §4。

## 2. 外部路径仍可换排

若有正量回落，取 GradedSections §1 中一个切点、两道固定读数排和固定正回落下界的正质量路径族。该文记号中改取
$$
 \delta=\min(1/1000,(\nu-9/16)/10),\quad \zeta=\delta/100,\quad
 u=3/16,\quad a_0=m^{-u},\quad U=m^{13/16},\quad W=C_0m^{5/8}.
$$
用该文 (3) 的二进尺度量。此时
$$
 \begin{split}
  \sum_r (B_r+L r^{-6}+mr^2 A_r) Z_r &= o(1),\\
  m\sum_r P_r+\sqrt m\sum_r B_r^{3/2}Z_r&=O(m^{-2\delta}),\\
   A_0=O(m^{-1/4}),\qquad Z_0&=O(m^{-9/8-6\delta}) .
 \end{split}                                                       \tag{1}
$$
几何输入要求 $u<1/5$。第二行的 $M$ 项主要幂次为 $3u+\zeta-\nu,1/2+3\zeta/2-\nu$，均有严格余量。其余主要幂次 $10u+\zeta-2,9u-2,7u+3\zeta/2-3/2$ 亦然。第一行及大尺度由同一公式。$Z_0$ 另有 $L m^{-2+4u}=L m^{-5/4}$，已纳入 (1)。

核对 GradedSections §§2–4。外层干净角度、碰盘路的平方和尾界及剔除的转步直接由 (1) 控制。留在 $2W$ 通道用 $m Z_{\rm fix}/W=o(1)$，因 $2u<\nu$。在 $|x|\le2m^{19/20}$ 去掉转步用
$W Z_{m^{-1/20}}=O(m^{5/8-\nu-3/20}+Lm^{5/8-2+1/5})=o(1)$。
中央角度平方和用 $W Z_0=o(1)$。低处取 $m^{.55}$ 仍满足 $m^{.55}Z_{\rm fix}=o(1)$，高处盘口和法向振幅的幂次不变。故在切点外部允许换排，保留的各路都有一段从最后转入至最初转出，投影亏损 $K\in[c g,C m^{-4/5}]$，全段真实地在同一参考排 $o(1)$ 内，切向误差 $O(K)$。与原文一样，外侧直达等号情形只用 [TangentDrop (2)](TangentDrop.md) 的单侧格号次序。

取 $k\le K<2k$、质量 $\ge c/L$ 的一档，在共同中部按高度列出该档的全部不同链。可在 $2C_1U\le|x|\le3C_1U$ 各取一侧面，满足 GradedSections (6)：
$$
         \text{两格缓冲误差}\le A_0,\qquad
          A_0\sum_{e\ {\rm 跨面}}l_e |b_e|\le C P_0 .               \tag{2}
$$
因为 $B_0=o(U)$，$A_0^2/U\lesssim P_0$，且 $A_0=O(\sqrt{k U})$。此后无须再选择侧面。各所选链有 $\|v'_P\|_2\le C\sqrt k$，导数均按实际横坐标取。整个局部的法向截力、体力绝对和均至多 $Z=C Z_0$。

## 3. 两类夹层的新求和

对入表链用 [TurningPorts §2](TurningPorts.md) 的法向平衡。最外口、非普通层、侧面及体力费用合计 $\le C(L Z_0+P_0)$，$L=\log(2m)$。普通层高度差 $\alpha h$，加宽费用 $N$，仍有
$$
       \sum h\le C W,\quad \sum\sqrt{hN}\le C\sqrt m\,L^{3/2},
       \qquad \sum_{R'\le Y_P<2R'} N\le C Lm/R'.                  \tag{3}
$$
按 $h$ 的二进档在每个 $R'$ 组用固定倍加宽的有界重叠，且 $\sum_{R'\le Y_P<2R'} h\le C R'$。取
$$
                        H_0=m^{1/4-3\delta}.
$$

* **薄层** $h(1+N)\le H_0$。在 (2) 的侧面内直接用 [SlopeProjection (3)](SlopeProjection.md)，因为 $H_0 A_0=o(1)$ 且 $H_0 L=o(U)$。给辅助链的功由各层内部自行处理，不能作为下界再计一次。全部这些层的 $G_{PQ}$ 之和至多
$$
 \begin{split}
 C(P_0+Z_0)+C Z_0\!
    \left[Wm^{-3}+\sqrt{k L}
               \left(W+\sqrt{H_0}\sum\sqrt{hN}\right)\right]
   \le C P_0+C Z_0 L^2(1+m^{5/8}\sqrt k).                       \tag{4}
 \end{split}
$$
所有开部体力互不重复，$A_0 J_{PQ}$ 的总额由 (2) 支付。这里保留了 $h$ 对根号项的影响。

* **其余普通层**。若 $h>H_0/2$，用 $\sum h$；否则 $hN>H_0/2$，用 (3) 第二项。因此总数
$$
            n_* \le C(W/H_0+\sqrt{m/H_0}\,L^{3/2})
                          \le C m^{3/8+3\delta} L^{3/2}.
$$
只对这些层用 TurningPorts §4 的 (12)。该节的逐路论证不使用其 $W\lesssim m^{.62}$ 的全表计数条件，只需 $h=o(U)$、$Uk^2=O(\sqrt k)$、$A_0\lesssim\sqrt{k U}$ 和小费用块的局部发展，均已满足。每个 $R'$ 档按三因子 Hölder 算
$$
        \sum_{\text{该档所余}}(k h N)^{1/3}
           \le C(k m L n_*)^{1/3}
           \le C (k m)^{1/3}m^{1/8+\delta}L .
$$
另外两项用 (3) 及 $\sqrt h\le h$。侧面缺头与体力仍合付 $C(P_0+Z_0)$。

合计，得到在两侧面内原选链步上的
$$
 \begin{split}
     \sum l_f b_f^2
       &\le C P_0+C Z_0 L^4
             \{1+m^{5/8}\sqrt k+(km)^{1/3}m^{1/8+\delta}\}\\
       &\le C k m^{-\delta}.                                     \tag{5}
 \end{split}
$$
末步用 (1)，除以 $k$ 后最坏在 $k\asymp1/m$。两侧面以外各路非转步的平方和一致 $o(g)$，而本档每路原中段的 $\sum b_f^2\ge k$。故 (5) 左侧至少 $ck/(2L)$，矛盾。$\square$

## 4. 反向代入

对任意预定的固定九窗组数，在 [NineBudget](NineBudget.md) 的量词下，先选 $\nu>9/16$、反力常数、两口的固定余量和预定的正误差，再取首段 $z>0$ 充分小、$n$ 充分大。按 [AllClean (1)](AllClean.md) 用违例子列即可从序列定理得到逐窗结论。并用 [CutBalance](CutBalance.md) 时仍须先按给定层数避开例外。对自应力和原 $B_y\ge c m^\nu$ 平衡，整链的等长双折齐备上界仍为 $.8051$，双大步类仍为 $.856$，与 [RowSlices (6)](RowSlices.md) 的混合上界也相同，允许上述正误差。

对原上墙力未过门槛的正则高压部分，现有预算只给 $O(m^{\nu-\xi})$，$\xi<1/9$。指数差的下确界由 $17/36$ 降至
$$
                            9/16-1/9=65/144 .
$$
还需降低门槛或转向实际连续得分积分。最紧的三个幂次是外层的 $M a_0^{-3}$、(4) 的 $m^{5/8}\sqrt k$、厚层的 $m^{1/8+\delta}(km)^{1/3}$。本篇既没有排除整链只付部分功，也没有给出九窗全连续的真实构型。

[核验程序](../certificates/slope_projection.py) 对 (1)、(3)–(5) 的边界幂次作有理数检查。

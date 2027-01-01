# 按高度选择换排投影、区间平均与端口振幅

[ProjectedSections](ProjectedSections.md) 把所有厚层都按同一个立方根界和一个统一的 $h\sqrt k$ 相加。后者在高处不必付到这么多，前者在少缺陷层可以改用平滑投影。几种局部估计必须在**同一对侧面**上成立。

## 1. 定理和共同输入

在 [GradedSections 定理 1](GradedSections.md) 的第一深窗起始序列，固定正小孔，$mg\to G\in(0,\infty)$，起始相对亏损趋于零的闭值全局最优者。按上墙力归一真实非负平衡为 $B_y=1$，$M=m^2\max_i |f_i|$，体力为距离和梯度除以 $n^2$ 的非负倍数，允许零。

**定理 1。** 固定任意 $\nu>14/25$，若 $M=O(m^{-\nu})$，则任取固定两口 $R<d_\pm<T$、任取 [ThroughLevels](ThroughLevels.md) 的竖力分解，
$$
              D_{\rm mid}=\int(a-b)_+\,d\mathfrak p=o(1).
$$
可用原上墙力 $B_y^{\rm orig}\ge c m^\nu$，常数 $c>0$ 固定。这里的 $R$ 是孔的斜支撑，$a,b$ 是同路在两口的向上读数。不需 $mg\le .51$。

**证明。** 假设有固定正量的回落。仍用 GradedSections §1 选一个斜切点、两道固定读数排及固定正回落下界的正质量路径。反射后 $x,y$ 为切向和外法向，接触步分量 $a_f,b_f$，轴力 $l_f$，$L=\log(2m)$。设
$$
 \begin{gathered}
   \delta=\min(10^{-4},(\nu-14/25)/10),\qquad \zeta=\delta/100,\\
   u=14/75,\quad a_0=m^{-u},\quad U=m^{61/75},\quad W=C_0 m^{47/75}.
 \end{gathered}
$$
$C_0$ 充分大且固定。采用 GradedSections (3) 的二进尺度量，最小尺度下标简写 $0$。核对得到
$$
 \begin{split}
   \sum_r (B_r+L r^{-6}+mr^2 A_r) Z_r &=o(1),\\
      m\sum_r P_r+\sqrt m\sum_r B_r^{3/2}Z_r&=O(m^{-2\delta}),\\
    B_0=O(m^{28/75+\zeta}),\qquad A_0&=O(m^{-19/75}),\qquad
                       Z_0=O(m^{-28/25-6\delta}).
 \end{split}                                                       \tag{1}
$$
具体地，第二行的主要幂次为 $3u+\zeta-\nu,10u+\zeta-2,9u-2,1/2+3\zeta/2-\nu,7u+3\zeta/2-3/2$，第一行的 $L r^{-6} Z_r$ 与 $m Q_r Z_r$ 同幂，其余直接代入。$Z_0$ 的无体力项为 $O(Lm^{-2+4u}+m^{-4})$。几何输入 $u<1/5$、留在通道的 $2u<\nu$、剔除中央转步的 $47/75-\nu-3/20<0$ 及 $47/75-2+1/5<0$ 都有余量。低处保留 $m^{.55}$，因 $.55<\nu$。所以 GradedSections §§2–4 至 (6) 的删除与取整均可使用。

留下的各路在末次转入、首次转出之间有同一参考排，切向投影亏损 $K\in[cg,Cm^{-4/5}]$。取质量 $\ge c/L$ 的 $k\le K<2k$ 一档，按公共区内的真实链去重，按参考高度 $-C\le Y_P\le3W$ 排序。每条链在 $|x|\le10C_1 U$ 有法向误差 $v_P=o(1)$，切向误差 $O(k)$，按实际横坐标 $\int|v'_P|^2\le Ck$。$C_1$ 固定充分大。$|x|\ge C_1 U$ 的外段非转步平方和逐路一致 $o(g)$。本区体力绝对和和法向截力各 $\le Z=C Z_0$。

取
$$
                   \rho=m^{3/8},\qquad \lambda=m^{-9/200}.
$$
在 $2C_1 U\le|x|\le 3C_1 U$，两侧各有固定正比例的截面满足
$$
    \text{宽 }2\rho+5\text{ 的双向缓冲内格误差}\le A_0,\qquad
         A_0\sum_{f\ {\rm 跨面}}l_f |b_f|\le C P_0 .              \tag{2}
$$
采用 GradedSections (6) 的证明，剔除的盘投影加宽后长度 $\le C B_0\rho=o(U)$，因每盘半径至少一。平均时 $A_0^2/U\lesssim P_0$，还满足 $A_0=O(\sqrt{k U})$。取面时还要满足下一节第一项的端点费用。

## 2. 按原层分账

由 [TurningPorts §2](TurningPorts.md)，所选链在两截面间的内部步满足
$$
       \sum l_f b_f^2\le C(P_0+L Z)+\sum_{\rm 普通层}G_{PQ}.       \tag{3}
$$
$G_{PQ}$ 为下链朝上减上链朝下的法向力读数，分别用 $v_P,v_Q$ 测，端点均在内。普通层有 $Y_Q-Y_P=\alpha h,\ Y_P>K_0 h$，$h$ 为正整数。记加宽三角形费用为 $N$，$H=h(1+N)$。对二进档 $R'\le Y_P<2R'$，按 [SlantLayers](SlantLayers.md) 及 [ProjectedSections (3)](ProjectedSections.md)
$$
 \sum_{R'} h\le C R',\qquad \sum_{R'}N\le CL m/R',\qquad
     \sum_{\rm 全部} h\le CW,\quad
     \sum_{\rm 全部}\sqrt{h N}\le C\sqrt m\,L^{3/2}.                \tag{4}
$$
前两和分别限于单档。缓冲取 $|x|\le 5 C_1 U$ 再留足 $C_3 h$，$W=o(U)$。不同夹层之间的开部点集不交，所有 $F_{PQ}$、$A_0 J_{PQ}$ 的总额由 $Z,C P_0$ 支付，记号见 [SlopeProjection §1](SlopeProjection.md)。以下给出其余费用。

**小而干净。** $h\le m^{.2},\ N\le\eta_0$。$\eta_0$ 取 TurningPorts §3 的小常数。先在 (2) 的允许面内用该节 (9)–(11) 选择左右面，然后固定，全表共用。因为 $\sum_{N\le\eta_0} N\le C\sqrt m\,L^2$，取各档 $C\min(R',Lm/R')$ 相加，侧面水平余项与两链切向项合计至多
$$
          C Z\left(m^{.2}\sqrt m\, L^2/U+W k+
                            W m^{.2}\sqrt{k/U}\right)\le C Z m^{.04}.
$$
逐项核对用 $47/75+.2-.4-61/150=.02$。这里用的是该节的分项估计，没有使用其全表假设 $W\lesssim m^{.62}$。

**小而有缺陷。** $h\le m^{.2},\ N>\eta_0,\ H\le m^{.28}$。以 $b_*\le C\sqrt k$ 用 [RankShiftProjection (1)](RankShiftProjection.md)。$J=1+\sqrt{H A_0}\le C m^{1/75}$，$H L=o(U)$，$\sqrt{H h}\,b_*=o(1)$。所有辅助链的公共最小水平力之和不超过同一侧面切向截力 $O(1)$。因为 $1+N\le C N$，(4) 给出合计至多
$$
 \begin{split}
      & C m^{1/75} A_0/U
       + C Z m^{1/75}\left(W m^{-3}
                           +\sqrt{k L}\,m^{.1}\sum\sqrt{hN}\right)\\
      &\hspace{18mm}\le C m^{-79/75}
                      + C Z L^2 m^{17/150}\sqrt{mk}.               \tag{5}
 \end{split}
$$
辅助链在两侧之间允许换排，只有所选原链在前面已经证明不换排。

## 3. 需要直接走法向路径的层

先列出下列三组，第二、三组都要求 $h>m^{.2},\ H\le m^{.28}$。

1. $H>m^{.28}$。其中 $h>m^{.28}/2$ 的至多 $C W/m^{.28}$ 个，其余 $h N>m^{.28}/2$。总数按 (4) 至多 $C m^{.36} L^{3/2}$。
2. $Y_P<m^{.54}$。按间隔不交及 $h>m^{.2}$，至多 $C m^{.34}$ 个。
3. $Y_P\ge m^{.54}$，且下述盘半径和至少 $m^{.2}$。用 [MovingDisks (1)](MovingDisks.md)，取 $\beta=.05$、余量 $c m^{-.46}$、指数 $\zeta$。普通层整个夹层满足所需距离，取 $c$ 足够小。共用总半径 $O(m^{.46+\zeta})$ 的盘，盘外格误差 $O(m^{-.08})$。对一层计所有法向投影触及 $[Y_P-5,Y_Q+5]$ 的盘。单盘半径 $r'\ge m^{.2}$ 时至多碰 $C(1+r'/m^{.2})$ 个这样的层。较小盘只碰有界个。故这一组至多 $C m^{.26+\zeta}$ 个。

对这三组用 [TurningPorts §4 (12)](TurningPorts.md) 的端口路径界，包括缺侧面时给端点补值。它只需 $h=o(U)$、$Uk^2=O(\sqrt k)$、$A_0\le C\sqrt{kU}$ 和上述发展条件。总数 $n_*\le C m^{.36}L^{3/2}$，各档以三因子 Hölder 取和，
$$
      \sum_{R'}(k h N)^{1/3}\le C(km L n_*)^{1/3}
                           \le C (km)^{1/3}m^{.12}L .
$$
$\sqrt{k h L(1+N)}$ 项总和至多 $C L^2\sqrt{mk}$，因为 $\sum\sqrt{h}\le\sqrt{n_* \sum h}$，$.36+47/75<1$。这里不可用 $\sqrt h\le h$ 后直接对全表计费。

对 $h\sqrt k$ 项，$Y_P<m^{.62}$ 的层用 $\sum h\le C m^{.62}$ 即够。若 $Y_P\ge m^{.62}$，则改为对原端口**直接读振幅**。再取 MovingDisks，$\beta=.1$，余量 $c m^{-.38}$。整个两链距孔满足此余量，盘外误差 $O(m^{-.24})$，盘半径和 $O(m^{.38+\zeta})$。盘外实际点的配号与原链相同，由全段误差 $o(1)$ 及公共格唯一性。连续碰盘段用原链导数的 Cauchy 界，所需横长不超过盘直径和的常数倍，较长缓冲保证可接到盘外。故在所用区间有
$$
           |v_P|+|v_Q|\le C (m^{-.24}+\sqrt{m^{.38+\zeta} k}).
$$
每个原口质量 $O(Z)$。全部这些高处层用此界替换整个逐路估计，其费用至多
$$
              C Z L^{3/2} \left(m^{.12}+m^{.05+\zeta/2}\sqrt{mk}\right).
                                                                    \tag{6}
$$
这一步使用离孔距离，与 §1 中取侧面的无盘缓冲不同。

## 4. 余层

余下 $h>m^{.2},\ H\le m^{.28}$，在 §3 第三组同一套盘下各层自身碰到的半径和小于 $m^{.2}$。任一从左至右的近直通辅助链（SlopeProjection (4)）有 $\sum b_f^2\le4 A_0$。在两端和盘外有公共标号，端部即使在本套盘内也可由 (2) 读数。连续碰盘段的法向振幅 $\le C\sqrt{m^{.2} A_0}=o(1)$。这里无须先有辅助链的排号，因整条路径由定义在原夹层内，两条越面步也在扩大五格的带内。故每次接回标号时排号相同。盘外近直步沿同一格排，整条链位于单一排 $o(1)$ 内。

可用 [SmoothProjection (1)](SmoothProjection.md)，因为 $H L\le m^{.28}L=o(\lambda^2\rho)$，$\lambda^2\rho=m^{.285}$。$N\le m^{.08}$、$\sqrt{Uk}=O(m^{1/150})$。除开部、侧面及 $O(Z W m^{-3})$，用 (4) 合计得到上界
$$
 \begin{split}
  C Z\sqrt k\left[
      W m^{-.2}\sqrt\rho+
      \sqrt{\lambda L}\left(W+m^{.14}\sum\sqrt{hN}\right)+
      W\sqrt{A_0}+\frac{W m^{.08}}{\sqrt\rho}\right]
       \le C Z L^2 m^{.1175}\sqrt{mk}.                            \tag{7}
 \end{split}
$$
其中 $h\sqrt N\le m^{.14}\sqrt{hN}$，第一项扣除 $\sqrt m$ 后的幂次是 $137/1200$，第二项至多 $.14-.0225=.1175$。若不作区间平均，第二项的幂次可达 $.14$。

## 5. 总和与反向检验

(3)–(7) 给出
$$
       \sum l_f b_f^2\le C(P_0+m^{-79/75})
        +C Z_0 L^4 m^{.12}\big[1+\sqrt{mk}+(mk)^{1/3}\big]
                     \le C k m^{-\delta}.
$$
最后除以 $k$ 最坏在 $k\asymp m^{-1}$，用 (1)。本档质量 $\ge c/L$，每路中段 $\sum b_f^2\ge K\ge k$，侧面外及越面步一致 $o(g)$，每边用到的原路径质量 $\le l_f$。左边至少 $c k/(2 L)$，矛盾。$\square$

在 [NineBudget](NineBudget.md) 的任意预定固定九窗组数下，先固定 $\nu>14/25$、反力倍数和两口余量，再给正误差，取首段 $z$ 足够小，最后 $n$ 足够大。由 [AllClean (1)](AllClean.md) 作违例子列，以上结论可用在每窗相应的高反力平衡上。并用 CutBalance 时仍先满足其避开条件。整链双大步类的 $.856$ 与等长双折齐备的 $.8051$ 上界沿用 [ProjectedSections §4](ProjectedSections.md)，允许所给误差。自应力直接适用。低于此反力门槛的正则段，高压连续损失界仍只为 $O(m^{\nu-\xi})$，$\xi<1/9$。指数差的下确界改为
$$
                         14/25-1/9=101/225.
$$
本篇缩小的是保证切点没有正量回落的条件。尚未证明任一九窗组的全部连续损失低于 $9z$，也未排除其余类型整链贡献。核验见 [smooth_projection.py](../certificates/smooth_projection.py)。

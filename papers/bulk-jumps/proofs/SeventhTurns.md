# 第七宽度的面积余量一直用到孔尖以外

沿 [StableRoof (1)](StableRoof.md) 的第一重极限，取 $R\ge R_7$ 充分近，
$$
      \delta=R-R_7,\quad H=T-R,\quad H_*=T-D,\quad
                   E_0=\Theta(R),\quad G=\lim mg\in(0,\infty).
$$
$D$ 仍是孔半高。采用 [LocalSlant](LocalSlant.md) 的非负平衡及 $B_y=1,\ \sum|f_i|=o(1)$。一切小量先在给定的第一重序列上读。以下常数与 $G$ 无关。每半先把原网两翼按 [SeamSplit](SeamSplit.md) 的高半边在左、低半边在右定向，上下实际的左右次序相反。

**定理 1。** 两半自真墙至任意固定 $D<d<R$ 截口的全部斜增高极限之和满足
$$
       \boxed{\quad R_o(d)\le C\big(\sqrt{G\delta}+G\delta+
                              \delta\big).\quad}                 \tag{1}
$$
式子同时约束每个固定截口，不保证末排到裸露孔尖的微观层一致。特别，若各第一重极限再令 $G\delta\to0,\ \delta\to0$，结论允许 $G$ 无界。无需 $M=O(m^{-1/2-\epsilon})$ 的额外反力条件。本篇不排除一般反力下水平步把力送上斜切线。

## 1. 接表列及两翼的范围

在 $t=H$ 取高度场迹，记同一物理半边一高一低两值为 $v_H^{\rm hi},v_H^{\rm lo}$。有
$$
          \sup_{\rm ess} v_H^{\rm lo}\le C\delta,\qquad
                  \int(1-v_H^{\rm hi})\,dx\le C\delta.             \tag{2}
$$
说明如何由原来的平方根估计取得一次界。按 SeamSplit 推论 2 的证明把原网抽成两张表，逐列末值条件用该文 (1)，$d_0=.004$。排数可用 $H_7-\delta-O(\tau)$，$\tau>0$ 是先固定的小缓冲。由 SeventhForce (4)，能量下界可用 $E_7-\tau$。两表反转一张并取补拼为整表；令 $m'$ 为表宽。对 [SeamSplit §2](SeamSplit.md) 的每道列缝，取
$$
       z_i=1-\max(p_i^-,p_{i+1}^-)-\max(p_i^+,p_{i+1}^+).
$$
这是该缝未占高度的下界。由 [LinearSlits (3)](LinearSlits.md)，在 $E=E_7-\tau$ 用光滑的价格参数及 $2H_7 E_7=q_7$，
$$
                  \frac1{m'}\sum z_i\le C(\delta+\tau).
$$
SeamSplit 定理 1 的末项给每表一个末排值 $\ge1-C(\delta+\tau)$，两表分别在相反半边取得。由末值条件，另一表在同侧距此列 $d_0$ 内的全部末值都 $\le C(\delta+\tau)$。把每半等分到长度在 $[d_0/4,d_0/2]$ 的区间；在已压低的任一区间找 $z_i\le C_{d_0}(\delta+\tau)$，在相邻两列之一即得高表值 $\ge1-C'_{d_0}(\delta+\tau)$，可压低相邻区间。有限次覆盖整半边，常数不依赖 $\tau,G$。精确等号 $\delta=0$ 也按此顺序取极限。

低表全部更早排同受上界。先传至 $t<H$ 再令 $\tau\to0$ 和 $t\uparrow H$，由锥序及 [DelayedWaves](DelayedWaves.md) 的时间连续性得到 (2) 首项。第二项由 [LinearSlits (4)](LinearSlits.md) 在 $d'\downarrow R$ 的接缝余量及首项，因为 $E_0\ge E_7$ 给 $B\le C\delta$，见 TurnBudget §4。反射只有两种，可取共同子列；两种同时给 (2) 在小 $\delta$ 时不可能。

对 $H<t<H_*$，令 $\theta=t-H=R-d,\ \xi=x-1/2$，两侧开区为 $\xi<-\theta$ 和 $\xi>\theta$。几乎处处有
$$
 \begin{array}{lll}
       v_H^{\rm hi}(x)\le v(x,t)\le1 &&(\xi<-\theta),\\
       0\le v(x,t)\le C\delta &&(\xi>\theta).
 \end{array}                                                     \tag{3}
$$
下界用锥序。为证上界，把任一侧的格点对应到对半的固定 $d_1\in(.0021,.0023)$。在对半高侧的每一小段长度 $.0002$ 上接表高值的平均亏欠为 $O(\delta)$。因 $R-d_1>.0005$，严格向内锥给对半此口的高侧高度至少 $1-C\delta$；低侧至少零。向上读时两端高度相加上界为一，理由如下。由正侧沿向右上斜线，$\xi+d>R$ 保证整个斜段避孔；负侧反射。若近竖墙（例如 $|\xi|>.45$）改向中心走一根斜线，始终在原侧且不遇孔。从本口到对半 $d_1$ 均走完整外部区域，斜投影沿线非减，两端水平位移极限为零。对半的物理高侧是本半的正侧。以上仅按几乎处处使用，可在固定小管中卷积后比较，再在无孔侧取极限；[CentralRoof §2](CentralRoof.md) 用的正是这种斜投影。对半固定口也可在上述区间取 Fubini 意义的好口，所有常数一致。于是得到 (3)。

## 2. 内层不必估计中央屋顶的逐点精度

对好隙用 [ClippedTurns (1)](ClippedTurns.md) 的有号量 $\zeta$。在 $H<t<H_*$ 内，$|\xi|<\theta$ 是 [VerticalCone (2)](VerticalCone.md) 的空竖力区域。实际位置与参考格位在所用紧集相差 $o(1)$，所以该开区不收路径时间测度，(3) 的路径上界使 $|\zeta|$ 也不收它。两条界线 $|\xi|=\theta$ 是速度一的线段，ClippedTurns (4) 又排除线上原子。两条外侧区间长度各大于 $.49$。由该文 (2)，在时间内部
$$
       \nu_t([0,1])\le
          5\int_{|\xi|>\theta}\partial_t^a v\,dx+
                                \mu_t\{|\xi|>\theta\}/\sqrt3.     \tag{4}
$$
第一行全宽比较后才用第二行估计两个区间；区间外不必比较 $\nu,\zeta$。

每列落在这两个外区之一的时间都是从 $H$ 开始的一段。由 (2)–(3)，在这些时间内的列高增量总和积分为 $O(\delta)$，其中高侧用 $1-v_H^{\rm hi}$，低侧用 $C\delta$。对两种相位的原网好带横格步，用 [TurnBudget §2](TurnBudget.md) 的逐列投影证明，在开区内 $\mu$ 至多为 $2G$ 乘各列时间跳高的平方和再对列积分。跳高在此至多一，故第二项时间积分为 $O(G\delta)$。这就从 (4) 得到内层上界 $C(1+G)\delta$。时刻 $H$ 无净斜原子，$0<t<H$ 直接用 TurnBudget (1) 及 $B\le C\delta$。两者合并即 (1)。$\square$

## 3. 条件与得分换算

若另有 [HalfRays 定理 1](HalfRays.md) 的假设，即固定 $\nu_0>1/2,\ M=O(m^{-\nu_0})$，包括自应力，则在 $\delta\to0,\ G\delta\to0$ 的上述第二重极限有
$$
                     Eg B_{\rm far}/B_y\longrightarrow 1 .        \tag{5}
$$
事实上取 $.002$ 两侧各一道固定 $D<d<R$ 的截口。按 [HalfRays §2](HalfRays.md) 的两半分流，两口高侧的总竖力为一到小量，低侧同样。严格界外由 (3) 及严格锥给实际读数：高侧下界可直接用 (2) 的区间平均向内传播，低侧下界零，严格外侧上界由 (3) 在稍后的开锥得到。界点若能带出正量超额，由 [RayLoss §2](RayLoss.md) 的先选出射口后回传及 StableRoof (2)，会在某个第一重序列违反 HalfRays 定理 1。这一步不要求 $G$ 在各第一重极限间一致有界。于是两口合计端部增高趋一。由 [SlowTrace (2)](SlowTrace.md) 及 (1)，右墙力乘 $Eg$ 也趋一。夹住远侧墙力得 (5)。

式 (1) 在较小的得分反力处仍适用，但一般不可在这些反力处使用 (5)。后者也保留 [NormWork (7)](NormWork.md) 转回得分时的范数因子。不能用墙功比值一替代对连续损失的上界。

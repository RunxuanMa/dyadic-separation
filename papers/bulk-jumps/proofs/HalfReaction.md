# 斜切点的内层不再提高外层的反力门槛

在 [OuterTangent](OuterTangent.md) 已能处理外层时，内部夹层曾经需要更大的上墙反力。这里用 [MeanFlow](MeanFlow.md) 一次处理所有有缺陷的层，以 [TwoAnchorTrace](TwoAnchorTrace.md) 处理干净层，不再按厚薄分档。得到与原外层相同的条件。以下用第一深窗 $1.29130<E<1.29600$ 的起始量词。

## 1. 定理

固定正小孔带，$mg\to G\in(0,\infty)$，$\alpha=\sqrt3/2,\ g=m-\alpha k_{\rm grid}>0$。取 [AllWings (1)](AllWings.md) 的起始序列，闭值全局最优者，实际非负平衡用上墙力归一至一，体力 $f_i$ 为得分梯度除以 $n^2$ 的非负倍数（含零）。$M=m^2\max_i|f_i|$。按 [ThroughLevels](ThroughLevels.md) 取上下两个完整长排口，$R<d_\pm<T$ 固定；$R$ 为极限孔斜支撑。对任一实际竖力分解，以 $a,b$ 自下向上读同一路在两截口的外侧端点高度，$\mathfrak p$ 为贯穿路径质量。

**定理 1。** 若 $M=O(m^{-\nu})$，固定 $\nu>1/2$，则
$$
                         \int(a-b)_+\,d\mathfrak p=o(1).
$$
特别对原始上墙力 $B_y^{\rm orig}\ge c m^{1/2+\epsilon}$ 的得分平衡，任意固定 $c,\epsilon>0$，以及非零非负自应力成立。不需 $mg\le .51$。不声称 $B_y^{\rm orig}\asymp\sqrt m$ 时也成立。

## 2. 初始选路和换排

反设结论失败。依 [GradedSections §1](GradedSections.md) 先用 ForwardWork (1) 对称化两口，以 [TangentDrop](TangentDrop.md) 选一处斜切点，固定正回落量下界和有固定正质量的路径族。以下 $x,y$ 为物理切、法坐标，$a_f,b_f$ 为单位接触方向分量，$l_f$ 为轴力。取
$$
 \begin{gathered}
  \delta=\min(10^{-3},(\nu-1/2)/10),\quad \zeta=\delta/100,\quad
        L=\log(2m),\\
  u=1/6,\quad a_0=m^{-1/6},\quad U=m^{5/6},\quad W=C_0m^{2/3}.
 \end{gathered}
$$
$C_0$ 为充分大固定常数。用 GradedSections (3) 的尺度量，最小尺度简记下标零。有
$$
 \begin{split}
  \sum_r(B_r+L r^{-6}+m r^2 A_r)Z_r&=o(1),\\
      m\sum_r P_r+\sqrt m\sum_r B_r^{3/2} Z_r&=O(m^{-2\delta}),\\
    B_0=O(m^{1/3+\zeta}),\quad A_0=C m^{-1/3},
            \qquad Z_0&=O(m^{-1-6\delta}).                         \tag{1}
 \end{split}
$$
第一、二行也是 OuterTangent §§2–3 的范围。小尺度体力主项的幂次为 $\zeta+3u-\nu,\ 1/2+3\zeta/2-\nu$，不含体力的主要幂次为 $10u+\zeta-2,\ 9u-2,\ 7u+3\zeta/2-3/2$。最小尺度 $Z_0\le C(M m^{-1/2}+L m^{-4/3}+m^{-4})$。$u<1/5$ 满足 [NarrowStress (1)](NarrowStress.md) 的输入。

故除去 $o(1)$ 质量，所有路径进入 $|y|\le W+1$，在 $|x|\ge C_1 U,\ |y|\le 2W$ 的外层，非转步角度平方和一致 $o(g)$。按 GradedSections §3，$m Z_{\rm fix}/W=O(m^{1/3-\nu})+o(1)$，可令全路留在 $2W$ 通道。外段转步只保留已检查投影误差的左上格步。这里要变动下列两处尺度。

* 中央禁止转步的范围改成 $|x|\le2m^{15/16}$。转步取 $|b_f|\ge1/4$。这部分流量至多 $C W Z_{m^{-1/16}}=o(1)$，因 $2/3-3/16-\nu<0$，$2/3-2+1/4<0$。$|x|\le2C_1 U$ 的非转步平方和积分 $\le C W Z_0=o(1)$。如 GradedSections (5)，末次转入至首次转出的投影亏损 $K$ 是半整数加端点误差，半整数只能为零，两端的单侧格号次序保证正下界。缺转步时仍取固定读数点。这给
$$
  c g\le K\le C m^{-3/4},\quad
       \sup |u_P|\le C K,\quad\sum_{\rm 中段}b_f^2\le 2K ,          \tag{2}
$$
因为转步端点最差误差为 $O(m^{-1+4/16})$。
* 用 $m^{1/2+\delta}$ 区分低、高的中段。法向振幅先有 $O(\sqrt{m K})=O(m^{1/8})$，横过 $x=0$ 给起始高度不低于 $-C m^{1/8}$。低处两端都在 $|y|\le2m^{1/2+\delta}$，删用此区任何转步的路只费 $C m^{1/2+\delta}Z_{\rm fix}=o(1)$。故两端是固定读数点，$K=O(g)$。用任意固定小 $\epsilon'>0$ 时 $|x|\ge\epsilon'm$ 的配号和内段 $C\sqrt{\epsilon'}$ 振幅，即有同一参考排及误差 $o(1)$。高处整个中段离孔至少 $c m^{1/2+\delta}$。取 [MovingDisks (1)](MovingDisks.md) 的 $\beta=\delta$、余量 $c m^{-1/2+\delta}$ 及指数 $\zeta$。盘外误差 $O(m^{-2\delta})$，总盘半径 $O(m^{1/2-\delta+\zeta})$。在连续碰盘段的振幅 $\le C\sqrt{m^{1/2-\delta+\zeta} K}=o(1)$。故高处也始终在同一参考排的 $o(1)$ 内。

对 $k\le K<2k$ 取一个路径质量 $\ge c/L$ 的二进档。此 $k$ 与 $k_{\rm grid}$ 无关。按 GradedSections §4 只列本档链的中部，在 $|x|\le 10 C_1 U$ 内使用。$C_1$ 足够大且固定，$m^{15/16}/U\to\infty$。去重后各链参考高度 $-C\le Y_P\le 3W$ 不同，$\int |v_P'|^2\le Ck$，体力绝对和与法向截力至多 $Z=C Z_0$。两侧候选区 $2C_1 U\le|x|\le3C_1 U$ 各有固定正比例截面可用：
$$
        \text{两格缓冲内格误差}\le A_0,\qquad
            A_0\sum_{e\ {\rm 跨面}}l_e |b_e|\le C P_0 .           \tag{3}
$$
因 $B_0=o(U),\ A_0^2/U\lesssim P_0$，见 GradedSections (6)。另有 $\sqrt k\lesssim A_0\lesssim\sqrt{k U}$，用 $-3/8<-1/3<-1/12$。

## 3. 两类相加

用 [TurningPorts §2](TurningPorts.md) 的法向功分解，只需 $W=o(U)$ 及原链的以上输入，不套用该文全表宽度假设。夹层高差 $\alpha h$、加宽三角形费用 $N$、普通层的 $K_0$ 按 [SlantLayers §3](SlantLayers.md)，预先扩大所有局部方块所需的常数。按 $Y_P$ 及 $h$ 分档，
$$
       \sum h\le C W,\qquad
       \sum_{\rm 普通层}\sqrt{hN}\le C\sqrt m\,L^{3/2}.              \tag{4}
$$
理由是每个 $R'\le Y_P<2R'$ 的普通档有 $\sum h\le C R'$，同一 $h$ 档的扩大层重叠有界，离孔 $\gtrsim R'$ 给整个 $R'$ 档 $\sum N\le C Lm/R'$。占用的横宽为 $O(U)$，$h=O(W)=o(U)$，可预留相应固定倍缓冲。

对所有 $N\le\eta_0$ 的普通层用 [TwoAnchorTrace (2)](TwoAnchorTrace.md) 同时选定左右面。在 [TurningPorts (9)](TurningPorts.md) 两侧的合计水平功余项至多 $C Z W(k+U^{-1})=o(Z)$。链切向费用 $C k Z$ 逐层相加至多 $C Wk Z=o(Z)$。法向侧项和非切向格边的水平侧项按 (3) 付 $C P_0$，体力付 $O(Z)$。此处开部内用实际两分量位移，内部接触功非负，贯通的同排恒定水平力有好符号，故这些确实是端口差的上界。

其余普通层 $N>\eta_0$，使用**同一对面**的 [MeanFlow (1)](MeanFlow.md)。因为 $\sqrt{h(1+N)}\le C_{\eta_0}\sqrt{hN}$，由 (4) 得
$$
 \begin{split}
   \sum_{N>\eta_0} G_{PQ}
       &\le C P_0+C Z L^3(1+\sqrt{Uk})(1+\sqrt{mk}).
 \end{split}
$$
实际开部体力互不重复，侧项也只在各自夹层内部端点计一次。把表内原链、最外两口、非普通层和原链越面步在 TurningPorts §2 的费用 $C(L Z+P_0)$ 加入，
$$
 \boxed{\quad
  \sum_P\sum_{\substack{f\in P\\两端在截面内}}l_f b_f^2
     \le C P_0+C Z_0 L^3(1+\sqrt{Uk})(1+\sqrt{mk})
                  \le C k m^{-\delta}.\quad}                     \tag{5}
$$
最后一步用 $k\gtrsim1/m,\ U\le m$ 及 (1)，所以即使 $\sqrt{Uk}$ 不小也不需另损幂次。本档每条中段的 $\sum b_f^2\ge K\ge k$，越面步及外侧非转步一致 $o(g)$。将原路径质量计入，各边不超过 $l_f$，(5) 左侧至少 $c k/(2L)$，矛盾。$\square$

## 4. 反向代入

按 [NineBudget](NineBudget.md) 先固定任意九窗组数，孔带、选网常数及 $mg$ 紧带，$R<d_\pm<T$ 两端有固定余量。先给定反力指数、倍数和正误差，再取首段 $z>0$ 充分小，最后 $n$ 足够大。由 [AllClean (1)](AllClean.md) 的违例子列，每窗相应平衡的 $D_{\rm mid}$ 都不超过给定误差。若用 CutBalance，则先作其能量选择。此时 [ThroughLevels (4)](ThroughLevels.md) 允许任意一致有界的高度检验，等长双折齐备的整链功至多 $.8051$，双大步类至多 $.856$，均允许预定误差。若再与 [RowSlices (6)](RowSlices.md) 的小幅类混合，且整链功趋一，仍差 $>.080$ 的整链功须有其他来源。

低于本门槛的正则高压段由 NineBudget (8) 仍只得 $O(m^{\nu-\xi})$，$\xi<1/9$。两指数差的下确界从 $101/225$ 降至
$$
                        1/2-1/9=7/18 .
$$
**内层夹缝已不需要额外幂次**。外层 (1) 的两项 $m M B_0 A_0\,a_0^3$、$\sqrt m\,M B_0^{3/2} a_0^3$ 在这里同时遇到平方根量级。不能从 (5) 推出九窗的连续损失小于 $9z$。而且依据 [LayerStress](LayerStress.md)，自应力和真实得分平衡都能使用的统一静力限制本身无法区分连续得分层和跳过层。本文没有假设不同窗口共享任何构型、体力或接触流。

核验见 [mean_flow.py](../certificates/mean_flow.py)。

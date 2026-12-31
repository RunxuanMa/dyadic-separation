# 每个点数的深窗起始段与带斜率支撑

[FirstClean](FirstClean.md)、[SupportBand](SupportBand.md) 原来都需去掉例外点数。现在直接用 [SameTransfer (1)](SameTransfer.md) 在同一个 $n$ 上测量外部缺数。起点可以在一小段中选，若是带斜率的极小点则连这步选取都不需要。

## 1. 同一批窗口

用 [PowerLayers §1](PowerLayers.md) 的孔带及 $\mathcal M_n$，$0<c_0\le mg\le C_0$ 任意固定。$\mathfrak l(E)=(F_n(1/m)-F_n(t_m(E)))/n$，对可行构型 $X$ 则用实际归一化损失 $\mathfrak l(E;X)$。取
$$
             0<\nu<\xi<\kappa<1/9,\qquad \Delta=m^{-\kappa}.
$$

**定理 1**　每个充分大的 $n$ 及每个 $m\in\mathcal M_n$ 均可取严格在 [WindowSum (4)](WindowSum.md) 内的开子窗 $(s,t)$，使 $t-s\asymp m^{-\xi}$，
$$
 \mathfrak l(s)=\mathfrak l^+(s)=a\le C,\quad
    0\le a-\mathfrak l^+(s-\Delta)\le C m^{\xi-\kappa},\quad
                       \mathfrak l(t)>a+1.                        \tag{1}
$$
窗口不依赖下文的 $h$。对各固定 $h>0$ 有 $z_h\in(0,1], C_h$，使下列结论成立。

* $s\le E\le t$，若 $\mathfrak l(E;X)\le a+z_h$，则 $X$ 在距当前孔至少 $h$ 处的全部外部区域有完整的格匹配，物理误差 $\le C_h/m$，包括墙、角。对闭值及右迹的全局最优者按各自得分适用。
* 以 $\mu$ 计首单位内部正则下降量，$p=-t_{\rm phys}F_n'(t_{\rm phys})/n^2$。有
$$
   \sum_{m\in\mathcal M_n}\mu\{p\le m^{1+\nu}\}
                  \le C n^{-(\xi-\nu)/2}.                        \tag{2}
$$
若 $J(n)\le B_0$，至少 $|\mathcal M_n|-B_0$ 个固定的窗在 $(0,z_h)$ 除去至多 (2) 右端长度的相对得分层后，同时有全局正则点，所有最优者有上述完整匹配，$p>m^{1+\nu}$。
* 特别取 $.111<\nu<\xi<1/9$。在这些正则点，对任一真实平衡及允许轴序，每个固定 $0<\omega<\nu-.055$ 均有 $B_y>m^\omega$ 或 [InnerGate (2)–(3)](InnerGate.md) 的两孔尖竖力、夹层功及障碍结论。这个二择在各窗可以不同。

**证明。** 置 $W=5\cdot10^5m^{-\xi}$，在 PowerLayers §2 取 $0<b_*<\min(1/4,(1-9\kappa)/2)$ 确定门槛 $e=e_n$。则 $\mathfrak l^+(e-W)\le C$，且 $t=e+W$ 处损失趋于无穷。由单调性
$$
       \int_{e-3W}^{e-2W}
          [\mathfrak l(E)-\mathfrak l^+(E-\Delta)]\,dE
                                              \le C\Delta .
$$
不等式用到左端再退 $\Delta$ 仍为正能量，故两项均非负。取非跳点 $s$ 使被积函数至多 $2C\Delta/W$。整段距 WindowSum 窗端仍有严格余量。若 $X$ 如上，按参照值换算 $d\le C$。沿提取极限的子列，SameTransfer (1) 及单调性给
$$
    \mathfrak l(E;X)\ge\mathfrak l^+(s-\Delta)
                         +\sum_D q_D L_*(z_D)-o(1)
                     =a+\sum_D q_D L_*(z_D)-o(1).                 \tag{3}
$$
在距极限孔至少 $h/2$ 的紧区域，$L_*$ 有统一正下界。取 $z_h$ 小于该下界之半及一，若此区域为空则任取。若在距离 $\ge3h/4$ 处不能完整匹配到 $o(1)$，按 MovingTest 定理 1 会有至少一个这样的正缺数组，与 (3) 矛盾。再用 [NoBubbles](NoBubbles.md) 及外部平方界，得所需误差。右迹构型在闭约束下可行。

(2) 的证明与 PowerLayers (1) 相同，每窗 $Z=ng^2p/(2\ell)$，低压贡献 $\le C m^{\nu-\xi}$，网格数有界。物理闭窗两两不交，端点原子不计。由 [CommonLayers (5)](CommonLayers.md) 的并集估计，取掉共同的正则例外层即得同时结论。最后一项用 InnerGate 的逐点多窗推论中的代数估计。$\square$

## 2. 任意预选斜率

取 $0<r_0<r_1<\kappa<1/9$。门槛 $e$ 同上，$b_*<(1-9\kappa)/2$。记物理得分损失
$$
 \begin{split}
    Z(E)&=\frac{F_n(1/m)}n-\frac{\ell(E) F_n(t_m(E))}{mn},\\
    A&=e-m^{-r_0/2},\qquad D^*=e+\Delta/4,\\
    B(q)&=\min_{A\le E\le e}\{Z(E)+q(e-E)\},
                      \qquad m^{r_0}\le q\le m^{r_1}.
 \end{split}
$$
$Z(E;X)$ 同样换为实际得分。此处 $Z$ 不是第 1 节的导数。$\left|Z-\mathfrak l\right|=O(1/m)$，包括右迹和实际值。

**定理 2**　每个充分大的 $n$、每个 $m\in\mathcal M_n$ 及上述全部 $q$ 同时有 $0\le B(q)\le C$。扩大区间到 $[A,D^*]$ 不改变极小点集。每个极小点 $a(q)$ 有 $0\le e-a(q)\le C/q$，是真跳或连续下折，且
$$
           \int_{m^{r_0}}^{m^{r_1}}q(e-a(q))\,d\log q\le C.       \tag{4}
$$
任意取这样的网格和 $q$ 的序列，若 $A\le E\le D^*$ 且
$$
             Z(E;X)+q(e-E)\le B(q)+o(1),
$$
则
$$
             \mathfrak l(E;X)=\mathfrak l^+(E-\Delta)+o(1).        \tag{5}
$$
因此每个固定孔外紧集都有完整匹配及 $O_{\rm loc}(1/m)$ 物理误差。特别地，若支撑处连续，则该点的**每个**全局最优者允许一个在全部接触及活跃墙上严格为正的真实得分平衡，满足 $B_x+B_y=2mq/(ng^2)$，并有完整外部匹配。

**证明。** 选 $\kappa<\theta'<1/9$ 足够接近 $\kappa$，使 $2b_*<1-9\theta'$。按 PowerLayers §2 在 $e-5\cdot10^5 m^{-\theta'}$ 有 $Z^+\le C$，用作竞争者即有上界。$E>e$ 时 $Z(E)\ge m^{b_*}/2-O(1)$，而 $q\Delta=o(1)$。$E=A$ 时斜率项趋于无穷。$Z$ 非负递增、左连续，所以极小点都在扩大区间内部。由 [PressureChords §§1–2](PressureChords.md) 的严格凹性、支撑斜率和所有最优者的乘子公式，得事件判定和所需平衡。$B$ 是非降凹函数，在可导处 $B'=e-a(q)$，不可导处的选择不改变积分，故 (4) 由两端之差给出。

任何所取近极小构型均有 $A+\Delta<E\le e$、$Z(E;X)\le C+o(1)$。代入 $E-\Delta$，得
$$
   0\le Z(E;X)-Z^+(E-\Delta)\le q\Delta+o(1)=o(1).
$$
左式由可行性及单调性。换为 $\mathfrak l$ 即得 (5)，用 SameTransfer (1) 完成证明。$\square$

**量词。** 定理 1 只在 $z_h$ 的区间内保证对应 $h$。若选损失 $o(1)$ 的正则点或用定理 2 的近极小构型，同一序列对每个固定 $h$ 最终有效。两定理均未证明 $B_y$ 一致有界，或允许把 $h$ 换为依赖 $m$ 的幂次。不同网格的平衡仍是独立的。

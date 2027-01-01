# 完整长排的快速开隙必须比相对得分速度再快一个网格因子

在 [TrimRows §3](TrimRows.md) 的同一个窗口和同一正则点可以另作一次检验。那里需要正比例**短排**，这里需要正比例**长排**，两次各允许其余项代付。特别之处在于完整长排的当前横隙总量很小。

## 1. 反方向的连续损失估计

固定 [NoLongCost](NoLongCost.md) 两个情形中任一个，能量窗、孔带、$0<c_0\le mg\le C_0$ 都按其自身条件。任给充分小的固定 $\gamma>0$，用该文的首段 $z$ 与完整匹配，基准网格长排横坐标为整数。用 [LongObservations](LongObservations.md) 的 $N^\circ$ 与 $\mathcal S^\circ$。

**定理 1。** 有 $\rho_\gamma>0,\ c_\gamma>0,\ C_\gamma,R_\gamma<\infty$。对所有充分大网格、每一合格的闭值全局最优者和**任意**至多 $\rho_\gamma m$ 条指定长排，存在行集 $\mathcal L$，满足
$$
 \begin{aligned}
 &d_{il}\le R_\gamma\quad(il\in\mathcal L),\qquad
   \sum_{\mathcal L}w_e s_e\le C_\gamma m,\\
 &W(v)+c_\gamma N^\circ(v)
                     \le C_\gamma\sum_{\mathcal L}w_e(L_e(v))_+
                     \qquad\text{对所有速度同时成立}.
 \end{aligned}                                                     \tag{1}
$$
墙面仅用参考标记。$\min(a_i,a_l)\ge3\gamma$ 的点对行只用斜步及未指定长排的横步。正则最优运动因而满足
$$
             Z\le C_\gamma/m+C_\gamma\sum_{\mathcal L}(w_e/m)(s_e')_+ .       \tag{2}
$$

**证明。** 取 NoLongCost 第 2 节相同的内图和例外集，外图则用 LongObservations (4)。在重叠区内图仍保障 $A_{c,0}$，换权后 $A_\ell^\circ$ 在较外侧有正下界，过渡区的保障同原文。令 $P$ 为正开隙支付总量，$M=A_{c,0}+A_\ell^\circ+B_w+\sum_{u_i\le3f_i}|v_i|$。用 LongObservations (3) 和 NoLongCost 第 3 节的内截断，得
$$
 \begin{split}
 N^\circ &\le C_\gamma(M+P)+C_\gamma\omega^2 N^\circ,\\
 W(v)&\le CP-cM+
    (\delta+C/L+C/T+C_\gamma\omega+o_\gamma(1))N^\circ .
 \end{split}
$$
首式常数只需固定匹配和孔带常数，独立于随后选的 $\delta,L,T$。固定 $\gamma$ 后把 $\delta,1/L,1/T$ 选足够小，再取内图参数、$\rho_\gamma$ 及网格下界。于是同时吸收，得到 (1)。此处允许 $R_\gamma$ 依赖 $\gamma$，未取 $\gamma\downarrow0$ 的一致短弦界。按 [SparseOpenings §3](SparseOpenings.md) 用真实墙速得到 (2)。$\square$

## 2. 完整长排的特殊预算

设 $\mathcal T$ 是任意一组从一竖墙到另一竖墙标号完整、整排 $a_i\ge3\gamma$ 的长排，含义只关乎格位，**不要求接触**。特别是给定 $d_0>D$ 并留固定余量、再取足够小的 $\gamma$，可用 $|j/(2m)-1/(2\sqrt3)|\ge d_0$ 的所有长排，$D$ 是连续孔在 $w=(y-1/2)/\sqrt3$ 上的半高。横步记为 $\mathcal T_h$，相应两竖墙标记记为 $\mathcal T_w$。

**引理 2。** 对每条这样的长排 $j$，有
$$
   \sum_{e\text{ 在 }j,\ e\in\mathcal T_h\cup\mathcal T_w} s_e
             =-\frac{Eg^2}{2}+
                 \sum_{e\text{ 为该排横步}}\frac{(\Delta_e Y)^2}
                                                {d_e+\Delta_e X} ,
   \qquad
         \sum_{\mathcal T_h\cup\mathcal T_w} s_e\le C_\gamma/m .    \tag{3}
$$
这里 $(\Delta_e X,\Delta_e Y)$ 沿排向右取物理坐标差，$d_e$ 是实际步长。

**证明。** $d_e-\Delta_e X=(\Delta_e Y)^2/(d_e+\Delta_e X)$，横差之和加两墙隙为 $\ell$，排上恰有 $m$ 步。分母一致大于一。对整片匹配、$a$ 留稍小余量的参考域，用 [BoundarySquares (1)](BoundarySquares.md)。位移至多 $C_\gamma/m$，边界格位只有 $O(m)$，由凸次水平集及方形的周长。故所取各排横步的 $\sum(\Delta_e Y)^2\le C_\gamma/m$，没有逐排重复这项上界。$\square$

沿正则支置 $P_e(H)=(w_e/m)(s_e'-Hs_e)_+$。定义
$$
 B_j(H)=\sum_{e\in\mathcal T_h\text{ 在 }j}P_e(H),\qquad
                       B_w^*(H)=\sum_{\mathcal T_w}P_e(H).
$$
把 $B_j$ 降序重排为 $B_{(l)}$，末尾补零。写 $P_{\rm other}(H)$ 为下述各项之和。

* 除 $\mathcal T_w$ 外的全部墙标记，两端 $a\ge3\gamma$ 的斜边与 $\mathcal T$ 外长排的此类横边，全部相加 $P_e(H)$。
* 对 $\min(a_i,a_l)<3\gamma,d_{il}\le R_\gamma$ 的点对，取当前总费用 $\sum w_e s_e\le C_\gamma m$ 的任意子集上 $P_e(H)$ 的最大和，按 (1) 的常数。

令 $q=\lfloor\rho_\gamma m\rfloor$。对任意 $H,L_1\ge0$ 同时有
$$
 \boxed{\quad Z\le C_\gamma\left[
    m^{-1}+H+L_1/m+P_{\rm other}(H)+B_w^*(L_1)+\sum_{l>q}B_{(l)}(L_1)
                                           \right].\quad}         \tag{4}
$$
把前 $q$ 排或不足时的全部排交给 (1) 排除。$\mathcal T$ 的行按 (3) 扣 $L_1s_e$，其余按 (1) 扣 $Hs_e$，即得 (4)。两竖墙的费用在指定排上也要保留，不能删端点标记。

## 3. 速度与总量

在 $0<D_{\rm loss}<z$ 的正则得分层，$D_{\rm loss}$ 是自开窗左端右迹起的归一损失。取固定充分小的 $\varepsilon_\gamma>0$，
$$
              H=\varepsilon_\gamma Z,\qquad L_1=\varepsilon_\gamma m Z .
$$
记
$$
                Q=P_{\rm other}(H)+B_w^*(L_1)+\sum_{l>q} B_{(l)}(L_1).
$$
则对一组九窗分别选择支与匹配后
$$
                 9z-\sum_{a=1}^9 H_{a,z}
                         \le C_\gamma\sum_{a=1}^9\int_{\mathcal G_a} Q\,dE
                            + O_\gamma(n^{-(1+\xi)/2}) .           \tag{5}
$$
$\mathcal G_a,H_{a,z}$ 同 NoLongCost (6)，不计端点跳。亦可取 $H=m^\nu,L_1=m^{1+\nu},\ 0<\nu<\xi$，末项变成 $O_\gamma(n^{-(\xi-\nu)/2})$。证明直接吸收 (4) 的相对项或支付窗宽乘常数项。

**推论 3。** 舍去各窗跳过的层、分割值和总长度 $O_\gamma(n^{-(\xi-\nu)/2})$ 的低速层，在其余共同层，对每个窗口及每条正则最优支都有以下二者之一。

1. $P_{\rm other}(\varepsilon_\gamma Z)+B_w^*(\varepsilon_\gamma m Z)\ge c_\gamma Z$。
2. 至少 $\rho_\gamma m/2$ 条不同完整长排各有
$$
              B_j(\varepsilon_\gamma m Z)\ge c_\gamma Z/m,\qquad
          \sum_{e\text{ 在该排},\ e\in\mathcal T_h\cup\mathcal T_w}
                                       s_e\le C_\gamma/m^2 .      \tag{6}
$$
这些排上各有一个非接触横步满足 $s'_e/s_e>\varepsilon_\gamma m Z$。

由 (4) 和 TrimRows 推论 5 的排序证明得到，末步删去费用较大一半排时用 (3)。墙标记单独代付时，也必须通过同样的 $mZ$ 相对门槛。把两文对同一 $\mathcal T$ 并用，在共同剩余项（孔层、斜边、墙及 $\mathcal T$ 外所有横边）都不足时，快速层上两种奇偶排须**同时**提供分散开隙，完整长排的门槛多一个 $m$。

**反向检验。** 只看没有跳的一组九窗。若 (5) 中 $P_{\rm other}$ 的积分和小于足够小的固定倍 $z$，则 $\mathcal T_h\cup\mathcal T_w$ 中的 $\sum_e(s'_e)_+$ 合计积分至少 $c_\gamma z$。设在这些正则部分分段选支、轴序及完整排，各段内用固定标号，段数合计 $K_1$。各段上按实际间隙之和积分，由 (3) 两端之差至多 $C_\gamma/m$。故
$$
       \sum_{a=1}^9\int_{\mathcal G_a}
             \sum_{\mathcal T_h\cup\mathcal T_w}(-s'_e)_+\,dE
                         \ \ge\ c_\gamma z-C_\gamma K_1/\sqrt n .  \tag{7}
$$
若不频繁换段，就须有可观的关闭量。当前预算本身不排除许多间隙轮流打开、关闭。也不能由 (7) 断言每条间隙必重复打开。这里没有压低 $P_{\rm other}$，仍未迫使真跳。


# 每条力臂的真实投影分布有端值，交叉点守恒一阶矩

在 [StarTrace](StarTrace.md) 的六条有向臂上保留全部荷载标记。这里不规定标记在每条臂上集中到一个值。也不把未加载的排和有荷载的排一起做算术平均。

## 1. 结论

取 [LinePower §1](LinePower.md) 的内区和 [LocalChords](LocalChords.md) 的局部条件，$G=\lim mg\in(0,\infty),\ s=\sqrt3,\ \beta=G/s$。在稍大内块有完整匹配，体力总模为 $o(1)$，有局部截力界。任取一晶向 $e$，用其为横向，在该系下 $W=(su,v)$，取 $|u|+|v|\le B$，$B$ 对全部坐标系共同。对参考平行于 $e$ 的实际接触，在中点附近放质量 $l_f/\ell$，附标记 $z=e\cdot W/s$，取任一端点。位置用单位方形。记弱极限为 $\omega_e$，其空间边缘为 $\tau_e$。两端的标记相差 $O(g)$，因为参考方向在接触上满足 $e\cdot\Delta W=-g|\Delta W|^2/2$。反向 $\omega_{-e}$ 将标记取负。

在任一直线 $L$ 平行于 $e$ 的内段，坐标 $x$ 沿 $e$，有
$$
             \omega_e|_L=dx\,\gamma_x(dz),\qquad
                    \gamma_x=\nu_x/G .                           \tag{1}
$$
这里 $\nu_x$ 是 [LoadQuantiles](LoadQuantiles.md) 的真实标记测度。确实其单格质量为 $g l_f$，平均位置改动 $O(1/m)$，选带取到线上限制。下文 $\Lambda$ 为该线上的法向截力。

**定理 1。** 对任意实 Lipschitz 函数 $h$，在内段有
$$
 \boxed{\quad
    \left|D\left(s\int h(z)\,d\gamma_x\right)\right|
       \le \big(2|h(0)|+16B\,\operatorname{Lip}h\big)\Lambda .
           \quad}                                                 \tag{2}
$$
因而在每一个内点 $P$ 及每条朝外半射线 $d$，以 $d$ 为正向时有单侧弱极限 $\gamma_d^P=\gamma_{0+}$，质量是 [StarTrace (2)](StarTrace.md) 的 $c_d$。取值时统一用普通点趋近。若 $T_r(X)=(X-P)/r$ 且标记不动，则
$$
 \begin{split}
 {1\over r}(T_r)_\#\omega_e
     &\ \rightharpoonup\
       \mathcal H^1|_{\mathbb R_+ e}\otimes\gamma_e^P
       +\mathcal H^1|_{\mathbb R_+(-e)}
                          \otimes(-\operatorname{id})_\#\gamma_{-e}^P,\\
                  &\boxed{\quad\sum_d\int z\,d\gamma_d^P=0.\quad} \tag{3}
 \end{split}
$$
和取六个朝外方向。标记分布用弱收敛，空间上六条线外的质量经过缩放趋零。

## 2. 所有积分的变差

令 $h(0)=0$，$h$ 非减且 $1$-Lipschitz，$F_h=s\int h\,d\gamma_x$。先证
$$
              D F_h\ge -p\,dx-4B\Lambda,                          \tag{4}
$$
其中 $p$ 是该线上该方向的功密度。用 [LocalChords §§2–3](LocalChords.md) 的排表，包括真正按荷载积分选择的分位排。用 $h$ 替代其中的 $k$，重新写该文 (7) 的第二式，内段没有墙项，得到
$$
            D A_h=D_h+
              [\varepsilon_- h(U^-)-\varepsilon_+h(U^+)+L_h].
$$
此处 $D_h$ 只计沿横坐标的变化，$A_h$ 是插值标记积分除以 $\beta$。括号按路径标签取极限。表值按右迹读，口的两项合计绝对值不超过 $2B$，所有内斜步上的 $|L_h|$ 至多 $2B$。后者因为同一标签的表排横移绝对变差不超过首末排的竖移差，由 [LoadQuantiles (2)](LoadQuantiles.md)，线性插值保持这个界。所用变差界对表值的右极限也成立。没有要求实际口投影在原子标签处等于表值，因为这是对**插值测试**的平衡。固定表时可先用卷积光滑的单调函数作测试。对一般 $h$ 也可先取分段线性逼近，按有限个正部测试的线性组合取等式，保留函数本身的斜率界再作极限。

按 [LocalChords (8)](LocalChords.md) 的证明，只用 $0\le h'\le1$，表排的负项由 $\sum_{\rm 表} q_j E_j/2\le p$ 支付，漏排段用该文 (6) 的两端负导数界支付，合计 $o_N(1)$。所以 $D_h\ge-p\,dx-\xi_N$，$\xi_N\ge0,\ \|\xi_N\|\to0$。由 LoadQuantiles (3) 有 $A_h\to F_h$ 于局部 $L^1$，得 (4)。

另一方面，用真实位移作测试，[LocalChords (7)](LocalChords.md) 首式直接给
$$
                    |D F_{\rm id}-p\,dx|\le2B\Lambda .
$$
对 $\operatorname{id}-h$ 用 (4)，故 $D F_h\le 2p\,dx+6B\Lambda$。若 $h(0)=0$ 且 $1$-Lipschitz，写成 $(\operatorname{id}+h)/2-(\operatorname{id}-h)/2$，两项均非减。相减给绝对变差至多 $3p\,dx+10B\Lambda\le16B\Lambda$，末步用 [LinePower (3)](LinePower.md) 的 $p\le2B\,d\Lambda_{\rm ac}/dx$。常值部分用 StarTrace (2)，即得 (2)。

因为标记支撑在同一紧区间，质量一致有界，只需在可数稠密的分段线性函数族上取 BV 单侧值，就得到全部标记的单侧弱迹。把空间限制在一条线上后作长度平均，余下的质量由 StarTrace (3) 控制，得到 (3) 第一式。

## 3. 功在交叉点没有点质量

每个无向晶向只选一个代表 $e$，令
$$
               \mathcal L=s\sum_{e\in\mathcal E}
                            e\int z\,d\omega_e(\cdot,z).
$$
在内区有 $\operatorname{div}\mathcal L=\sum_e\mathcal P_e$。事实上用紧支光滑函数 $\chi$ 乘实际 $W$ 测试原平衡，内部边沿实际方向的位移差是 $g|\Delta W|^2/2$，乘 $\chi$ 的差商项趋于 $\int\nabla\chi\cdot d\mathcal L$，两项相加趋零。分开写差商时可以对两端取平均。实际单位方向和参考方向相差 $O(g)$，局部 $\sum l_f/\ell$ 有界，体力总模趋零。这里使用真实接触等式。

右边没有点质量，也可直接用 $\mathcal P_e\le C G\tau_e$ 及 StarTrace 的线性增长界。在 $P$ 附近用 $\chi((X-P)/r)$，令 $r\downarrow0$。按 (3) 首式，每条外臂对 $\int\nabla\chi\cdot d\mathcal L$ 的缩放极限贡献恰为 $-s\chi(0)\int z\,d\gamma_d^P$。加总得 (3) 末式。$\square$

**注意。** 一阶矩守恒允许同一点有正负两项同时很大。也不允许由 (3) 推断沿一条臂的压力一定来自另一条指定的臂。对超过两侧宏观值的部分仍需另作比较。

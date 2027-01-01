# 第七宽度附近，中央开带三向功由位移积分误差直接控制

本篇对接副分支 [StableRoof](../bulk-jumps/proofs/StableRoof.md)。在该文适用的参数带，开带可以绕过 [GateRanks](GateRanks.md) 所需的入口条件 (C)。也不必假设竖力分布对称。要点是把实际接触功的测试放到一块比做功区稍大的矩形内。该矩形包括的上下两半，改用同一物理方向后，目标位移恰为同一个常向量。

## 1. 定理及量词

采用 StableRoof (1) 的第一重序列，加上 [RayTransfer §1](../bulk-jumps/proofs/RayTransfer.md) 的闭值最优、完整孔外标号及高压平衡条件。即 $B_y=1$，归一体力总模趋零，允许非负自应力。每个第一重极限 $G=\lim mg$ 有限且为正。$R$ 为该极限的斜支撑，$D$ 为孔半高，$w=(y-1/2)/s,\ s=\sqrt3$。以 $\mathcal E$ 记 StableRoof (2) 的带权积分误差，$\mathcal P_{\rm open}$ 计两翼 $|w|<D$ 内三向实际接触功的极限测度总质量，使用 [LinePower §1](../bulk-jumps/proofs/LinePower.md) 的 $g/2$ 系数。按开集内部耗尽，过渡高度上的质量不计入。若只计一翼，结论相同。

**定理 1。** 在 $R_7$ 的一个固定邻域中，有不依赖 $G$ 的常数 $C$，使
$$
              \boxed{\qquad
                 \mathcal P_{\rm open}\le C\,\mathcal E .
                    \qquad}                                       \tag{1}
$$
特别地，
$$
 R=R_7\ \Longrightarrow\ \mathcal P_{\rm open}=0,\qquad
 R\longrightarrow R_7\ \Longrightarrow\ \mathcal P_{\rm open}=o(1).
                                                                    \tag{2}
$$
趋零一致于第一重极限的选择。常数依赖固定的几何缓冲，不给出数值小常数。这里先取每个第一重极限，再比较不同的第一重极限；允许后一步的 $G$ 无界。

**范围。** 按 [WingPower §2](WingPower.md)，对每翼只需计入
$$
                   0\le x\le a-|w|,\qquad a=1/2-R ,
                                                                    \tag{3}
$$
其中 $x$ 从本翼的墙向孔量。该集合有固定孔外余量。使用的功是公共参考格上的三向功。若考察没有公共格标号的缩小孔邻域里另行定义的功，须另证二者一致。(1) 不把完整排、$|w|=D$ 上的力或功、随 $m$ 缩窄到过渡高度的带计入。

## 2. 做功区外的常值矩形

在 [CentralRoof (1)](../bulk-jumps/proofs/CentralRoof.md) 的公式中，额外高度 $1+c$ 只在 $q<|w|<R$ 且 $|\xi|<R-|w|$ 的区域，$\xi$ 以方心为原点。因 $0<q<D$、$R>2D$，且水平孔支撑为 $sD$，在 $R_7$ 的固定小邻域可选统一 $\delta>0$，满足
$$
       10\delta<\min(q,R-sD,R-D,D).
$$
使用 [NormWork §1](../bulk-jumps/proofs/NormWork.md) 所用孔参数的连续性。因而
$$
      \mathcal R=\{0<x<a+4\delta,\ |w|<D+4\delta\}                 \tag{4}
$$
完全避开闭孔及额外高度区。下半的高侧为物理左侧，上半的高侧为物理右侧，按同一全局向上为正时上半竖移是 $1-v_{\rm 向内}$。在 (4) 中，真实位移除以 $g$ 的宏观目标在左翼为 $W_0=(0,1)$，在右翼为 $W_0=(0,0)$。交换高侧时交换两翼。水平坐标可各自取向内为正。参考墙的 $O(\sigma/g)=o(1)$ 平移不影响结论。

在矩形内 $A_R=|\partial_x V_{1-b}|$ 有统一正下界，$B_R=|\partial_y V_{1-b}|\ge c_*|w|$。例如对区域积分中的核 $|z-z'|$，横向二阶导数为 $(y-y')^2/|z-z'|^3$，纵向用 $(x-x')^2/|z-z'|^3$。只在与相应坐标分离的固定正面积外部块积分就得统一正下界，其他部分由凸性不减。利用两坐标中线的反射对称性即得上述界。因此
$$
               \int_{\mathcal R}|w|\,|W-W_0|\,dx\,dw
                                    \le C\,\mathcal E .            \tag{5}
$$
这里 $W=(su,v)$ 的 $v$ 已按同一全局方向换算。

## 3. 从面积误差到真实格点，分两步取极限

先有
$$
 \operatorname*{ess\,sup}_{0<x<a+2\delta,\ |w|<D+2\delta}
                      |W-W_0|\le C_\delta\,\mathcal E.           \tag{6}
$$
考虑 $x\ge\delta$，先在稍大一点的内矩形工作。若某普通点 $|W-W_0|>\lambda$，六个有向晶向中一个投影超过 $c\lambda$。按 LinePower (1) 沿它走固定长度 $c'\delta$，该投影非减。在这段几乎每一点，另两个晶轴中至少一个有向投影也超过 $c''\lambda$，因为任两轴是一组基。取用同一方向的一批起点，长度至少第一段的四分之一，再沿新方向走同样长。两方向夹角的正弦有统一下界，得到面积至少 $c_1\delta^2$ 的点集，均有 $|W-W_0|\ge c_2\lambda$。按有限个方向对 Fubini 零测例外预先取交即可。也可先在内矩形对 $W$ 卷积，沿光滑化场作此比较，再按 $L^1$ 收敛取极限。该点集中至少一半在 $|w|\ge c_3\delta$，因为其横向宽度不超过 $C\delta$。用 (5) 得 $\lambda\le C\delta^{-3}\mathcal E$。

近墙部分用 [WingTraces §1](../bulk-jumps/proofs/WingTraces.md) 的 $u\ge0$ 及水平单调，先把 $u$ 夹在零和稍内侧的值之间。完整排上 $u=0$。再从近墙点沿右上及右下两个方向各走横距 $\delta$，由 $v+u$ 和 $v-u$ 的斜向单调分别给竖移的上、下界。内区估计需要的稍大范围可取 $x\ge\delta,\ x<a+3\delta,\ |w|<D+3\delta$，前一段的 $c'$ 取得足够小。得到 (6)。

再固定**一个**第一重极限，令 $K$ 是 (6) 内的任意内紧块。则
$$
            \limsup_m\ \max_{P\in K}|W_P-W_0|
                                      \le C'_\delta\,\mathcal E.  \tag{7}
$$
这里 $W_P$ 是真实格位的位移除以 $g$，可用参考位置选 $K$。具体地，若沿子列有格点偏差大于 $\lambda>C'_\delta\mathcal E$，重复上面的两向传播。离散传播每步可能损失 $C_{\rm loc}g$，由固定紧邻域的位移界及分离得到。两段长度各取 $\lfloor r m\rfloor$，$r>0$ 先按本极限的 $G$、位移界、紧块缓冲及 $\lambda$ 选小。如此每段总损失小于固定小比例的 $\lambda$。得到面积下极限至少 $c r^2$ 的格胞，偏差大于 $c'\lambda$。$C'_\delta$ 取到 $c'C'_\delta>2C_\delta$ 即与 (6) 及强 $L^1$ 收敛矛盾。$r$ 可以极小，**不进入 (7) 的系数**。对 $\mathcal E=0$ 任取 $\lambda>0$。本步不要求在两重极限中有共同的收敛速率。

## 4. 在开带内对真实平衡作功

在 (4) 内选非负光滑截断 $\chi=f(x)h(y)$，先固定 $0<\rho,\eta\ll\delta$。$f$ 在 $[2\rho,a]$ 等于一，在 $x\le\rho$ 或 $x\ge a+\delta$ 等于零，两段导数分别有 $C/\rho,C/\delta$ 界。$h$ 在距两界面至少 $2\eta$ 的开带内为一，在两端距离小于 $\eta$ 时为零，导数界 $C/\eta$。二者取值不超过一。对实际平衡测试 $\chi(W_P-W_0)$，按 [StrainPower (5)](../bulk-jumps/proofs/StrainPower.md) 的中点恒等式，体力项趋零，内部功不受减去常向量影响。用 (7) 得
$$
 \int \chi\,d\mathcal P\le C'_\delta\mathcal E
    \sum_{e=H,A,B}\int
       (|e_x|\,|f'|h+|e_y|\, f|h'|)\,d\tau_e .                    \tag{8}
$$
这是对真实的带标记边项取绝对值再取极限，没有将其换成平滑位移在极限应力上的功。

按 [GateArms (1)](GateArms.md)，$\operatorname{tr}\Sigma$ 在全开带投影到横轴的密度有界于 $8m_0/s$，故含 $f'$ 的费用至多 $C m_0$。又 $\sum |e_y|\tau_e=\Sigma_{yy}/\alpha$，其高度投影密度恰为 $m_0/\alpha$，含 $h'$ 的费用也至多 $C m_0$。这里 $m_0$ 是本翼的竖力总质量。两者都与截断厚度无关。令 $\rho,\eta\downarrow0$，用 (3) 和非负性得到本翼界。墙端不漏质量，见 [WallInflow §3](WallInflow.md) 及 WingTraces §1。两翼合计 $m_0\le1$，得 (1)。最后由 StableRoof (2) 得 (2)。$\square$

**有限序列的读法。** 在第七宽度附近可先给定任意精度，再选参数带，最后固定所用网格的 $mg$ 紧带。对于离 $|w|=D$ 留固定距离、公共参考格上的任意固定核心紧块，首段损失充分小时归一实际功的同类上界由反证抽列得到。若让截断宽度随 $m$ 缩小，(8) 的弱极限步骤需要新估计。

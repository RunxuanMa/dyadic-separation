
# 宏观功与真实接触功的差，全部沿可数条直线传递

[StrainPower (5)](StrainPower.md) 留下了两种测功在截口上的差。这里识别这个差在整个内区的支撑，并逐线写出它的散度。只用对称梯度的局部有限性、格上分离和实际平衡。尤其不假设在竖力或横力下真实位移能由平面平均逼近。

## 1. 定理

取 [StarShift](StarShift.md) 和 [SideChords](SideChords.md) 的内区。使用单位方形的欧氏坐标。记实际接触功为 $\mathcal P$，极限应力为 $\Sigma=\sum e\otimes e\,\tau_e$，$\mu=\operatorname{tr}\Sigma$。取所有平行于 $e$ 且 $\tau_e$ 在其上有正质量的直线，三个方向合起来记作 $\mathcal A$。它们至多可数，由局部有限和同向直线不相交。若工作区与一条线相交有多个开分支，下文只在这些开分支内取导数。

在每条线上沿正向 $e$ 取坐标，使用 [SideChords](SideChords.md) 的 $X_C,Y_C,K_C=X_C-Y_C$。取任意一个固定光滑非负单位质量核，支持紧，按
$$
 W^\delta(X)=\int W(X+\delta v)\varphi(v)\,dv,\qquad
     \theta_e=\int_{\det(e,v)>0}\varphi(v)\,dv
$$
作平滑。取 $C=\theta_e U^++(1-\theta_e)U^-$。中心对称核时是两侧平均。记 $dx_L$ 为线上长度，$D_L$ 为线内导数，$p_L$ 为 [LinePower](LinePower.md) 的功密度。

**定理 1。** 在开内区有
$$
 \begin{split}
    \mathcal L-\lim_{\delta\to0}\Sigma W^\delta
         &=\sum_{L\in\mathcal A} e\,K_C\,dx_L ,\\
    \boxed{\quad \mathcal M^\theta
         :=\lim_{\delta\to0}\Sigma:\nabla W^\delta
           =\mathcal P-\sum_{L\in\mathcal A}D_L K_C\ \ge0 .\quad}   \tag{1}
 \end{split}
$$
$\mathcal L$ 是 [StarMarks §3](StarMarks.md) 的真实功通量。两个极限均为局部弱极限，不必再抽子列。两个和都按局部全变差绝对收敛。故宏观功也全部集中于这些线。没有额外的平面项或由别的曲线集中产生的项。在每条线上去掉原子后，
$$
        (\mathcal M^\theta|_L)_{\rm na}
                      = p_L\,dx_L-(D_L K_C)_{\rm na}.              \tag{2}
$$
在相交点，必须把全部相交直线的导数原子相加再取负号。中心对称核的极限记为 $\mathcal M$。

更一般地，在每条线上**独立**取任一非减阈值 $C\in[\min U^\pm,\max U^\pm]$。对非负光滑紧支 $\chi$，令 $B$ 为支撑邻域内 [StarMarks §1](StarMarks.md) 的共同界。则
$$
 \begin{split}
 \boxed{\displaystyle
 \sum_L\int \chi\,\big(|D_L X_C|+|D_L Y_C|\big)
    \ \le\ 4\mathcal M_{\rm atom}(\chi)
       +\sum_L\int(8B\beta\chi+|\partial_e\chi|)(X_C+Y_C)\,dx_L .}
                                                                    \tag{3}
 \end{split}
$$
右边最后的和可用 $2s B\int(8B\beta\chi+|\nabla\chi|)\,d\mu$ 控制，$s=\sqrt3,\ \beta=G/s$。任意独立选择的阈值不一定能来自同一个核，(1) 仍按指定核使用。

## 2. 由两段格步把一点读数扩到正面积

设格位的参考位置已除以 $m$，实际位移是 $gW_i$，$g=O(1/m)$。在稍大内紧块中每个晶向 $d$ 有
$$
             d\cdot(W_{i+d}-W_i)\ge-Cg .
$$
下标为原格距一的参考点。记 $P$ 为内点，$\overline W_r$ 为宏观场在 $B(P,r)$ 上的平均。对一切趋于 $P$ 的实际格位 $i_m$，有
$$
 \limsup_m |W_{i_m}-\overline W_r|
        \le C r+C\,\fint_{B(P,r)}|W-\overline W_r| .               \tag{4}
$$
固定充分小 $r$ 后才取 $m$ 极限。

证明如下。在六向中选 $d$ 使 $d\cdot(W_{i_m}-\overline W_r)$ 至少为其模的一半。沿 $d$ 走 $1,\ldots,N=\lfloor rm/5\rfloor$ 步，每一终点该投影至少为起值减 $Cr$。写 $d=d_1+d_2$，其中 $d_1,d_2$ 是两侧相邻单位晶向。对每个终点选一个 $d_j$ 使投影至少为上述下界的一半。保留同一 $j$ 的至少 $N/2$ 个终点，从每处沿 $d_j$ 再走 $1,\ldots,N$ 步。所得格位两两不同，因为 $d,d_j$ 线性独立。每处位移偏离平均的模至少为原始偏差的四分之一减 $Cr$。格胞全在所取球内，合计面积至少为 $c r^2$。用格胞场的局部强 $L^1$ 收敛即得 (4)。

## 3. 没有直线力的位置

令 $\kappa=|\operatorname{sym}DW|$。这是局部有限测度，因为三个非负的方向导数 $\partial_e(e\cdot W)$ 确定对称梯度的三个分量。若
$$
                            \kappa(B(P,r))/r\to0,                 \tag{5}
$$
则 (4) 的平均振幅趋零。否则取 $r_i\downarrow0$，在全平面内局部考察一致有界的 $W(P+r_i X)$。每个固定球上的对称梯度总变差趋零。由 [NoBubbles](NoBubbles.md) 使用的局部紧性（截断后用 $\Delta W=2\operatorname{div}\operatorname{sym}DW-\nabla\operatorname{tr}\operatorname{sym}DW$）可取子列局部强 $L^1$ 收敛。极限对称梯度为零，各二阶导数为零，故为刚体运动。在全平面有界，只能为常数。单位球上的平均振幅因而趋零，矛盾。

条件 (5) 在 $\bigcup\mathcal A$ 以外对 $\mu$ 几乎处处成立。事实上 [StarTrace (3)](StarTrace.md) 给这些位置 $\mu(B(P,r))/r\to0$，若某臂有正强度，则该线已有正质量。由有限测度的微分定理，局部 $\kappa(B(P,r))/\mu(B(P,r))$ 在 $\mu$ 几乎处处有有限极限，故得 (5)。

在满足 (5) 的位置，取趋向 $P$ 的格位且令位移沿子列收敛。由 (4)，所有这类极限相同且 $\overline W_r$ 趋于该值 $W_*(P)$。平均振幅趋零，故任何上述平滑也趋于 $W_*$。在 $\omega_e$ 支撑的每一点 $(P,z)$，可用趋向它的有载格边及标记逼近，由弱收敛和开集正质量即可。于是在线集外 $\omega_e$ 的条件标记几乎处处就等于 $e\cdot W_*(P)/s$。这一步不依赖各接触荷载对格位计数的一致可积性。

在直线集上，$\tau_e$ 只计与本方向平行的各线，由 [StarTrace §2](StarTrace.md) 的法向分解。对每条这样的线，$e\cdot W^\delta/s$ 局部按长度强收敛到 $C$，由两侧强迹和长度方向的平移连续性。直线荷载密度局部有界，故可在此密度下取极限。其余各线可按 $\tau_e$ 的总质量截尾。三组之和给 (1) 第一式，因单线的真实通量恰为 $s e\int z\,d\gamma_x\,dx_L$，而 $X_C+Y_C\le 2s B\, d(\tau_e|_L)/dx_L$。

## 4. 先证明导数可求和，再取散度

对于每条线，$D_L X_C$ 的正部和 $-D_L Y_C$ 的正部在非原子部分由 [SideChords (1)](SideChords.md) 各自的第一项控制。所有原子上的这两种正部，按该文 (2) 和 [StarBudget (3)](StarBudget.md) 总和至多 $2\mathcal M_{\rm atom}$。因为 $|\nu|=2\nu_+-\nu$，对有限条线的上述两个导数分别应用，再将有符号项对 $\chi$ 分部积分，得到 (3) 的有限和上界。增加直线数即可，右边末项有已证的总质量控制。此证也表明对所选有限条线不必把 $\mathcal M_{\rm atom}$ 重复计费。

所以 (1) 第一式可在分布意义逐项取散度，所得和在测度意义局部绝对收敛。真实一侧的散度是 $\mathcal P$，见 StarMarks §3。另一侧平滑后为非负测度，因 $\operatorname{div}\Sigma=0$ 且三向投影导数非负。其分布极限因而也是局部弱测度极限，得 (1) 第二式。由 LinePower 的单线密度及可数性，$\mathcal P=\sum_L p_L\,dx_L$。任意两条不同直线至多交一点，得到 (2)。$\square$

**注意。** $\mathcal M^\theta$ 没有线外来源，并不表示 $\mathcal M^\theta=\mathcal P$。两者在取无边界权的区域上比较，仍须处理穿过边界的 $K_C$。本篇只在有完整格和统一位移界的开内区工作，未把墙、孔边和完整排的过渡处当成内点。

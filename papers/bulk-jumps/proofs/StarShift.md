
# 沿一组力臂平移，控制另外两组的投影差

在 [StarMarks](StarMarks.md) 的内区。所有长度用单位方形的欧氏坐标。取任一点 $P$，过它有三条晶向轴。每条轴的两臂合起来有一个实际投影一阶矩，另有由两侧常规迹各自给出的一阶矩。**每两条轴**的实际量之和都不超过常规平均的相应和。这允许只检查其中两条轴，例如在一条全横排和两种斜力相交时把水平一阶矩完全消掉。还可以对全部交叉点求和。

## 1. 点态和求和结果

仍取 $\mathcal E=\{e_0,e_1,e_2\}$，正向依次与横轴成 $0,60,120$ 度。按 $e$ 测 $x$，原点为 $P$，逆时针直角旋转的方向为正法向。记 $U_e^\pm$ 为 $e\cdot W/s$ 的正负法向宏观迹，$s=\sqrt3$。两迹沿 $e$ 非减，故另有 $x=0$ 的左右端值。记
$$
 \begin{split}
       Z_e &= \int z\,d(\gamma_e^P+\gamma_{-e}^P),\\
       R_e^\sigma&=c_e U_e^\sigma(0+)-c_{-e}U_e^\sigma(0-),
                                                        \quad \sigma=\pm,\\
       D_e^\sigma &= Z_e-R_e^\sigma,\qquad
       K_e=(D_e^++D_e^-)/2,\qquad T_e=(D_e^+-D_e^-)/2 .           \tag{1}
 \end{split}
$$
注意负向臂的标记已取反。按 [StarMarks (3)](StarMarks.md) 有 $\sum Z_e=0$。$K_e$ 是本轴上实际一阶矩减常规平均一阶矩的净变化，以荷载 $l_f$ 为单位。对 $v$ 不平行于 $e$，写 $\sigma(e,v)=\operatorname{sgn}\det(e,v)$。

**定理 1。** 对每个非零平移方向 $v$ 有
$$
               \boxed{\quad
                 \sum_{e\not\parallel v} D_e^{\sigma(e,v)}\le0 .
                       \quad}                                    \tag{2}
$$
令 $\mathcal M$ 为 [StrainPower (1)](StrainPower.md) 用中心对称非负光滑核取得的宏观功的任一弱极限。则
$$
 \begin{split}
       C(P)&=-\sum_e K_e=\mathcal M(\{P\})/s,\qquad C(P)\ge0,\\
       K_e+K_f&\le0\quad(e\ne f),\\
       \sum_e|K_e|&\le3 C(P),\qquad
           \sum_e|T_e|\le 3 C(P).                               \tag{3}
 \end{split}
$$
特别对任一相对紧 Borel 集 $B$，
$$
       \sum_{P\in B}\sum_e\max_{\sigma}|D_e^\sigma(P)|
                  \le {6\over s}\,\mathcal M_{\rm atom}(B) .      \tag{4}
$$
只需把 $P$ 看作普通内点，不要求六臂全非零。若右侧为零，则每个点、每一条轴的真实一阶矩净值都与各自两侧的常规读数相等。

## 2. 平移方向不平行于任何轴

固定光滑非增的 $\chi$，在 $[0,1]$ 上为一，$[2,\infty)$ 为零。用 $\chi_r(X)=\chi(|X-P|/r)$。先取固定小 $r$。对足够小的 $h>0$，把 $W$ 在 $X+hv$ 附近半径 $\epsilon h$ 内用光滑非负单位质量核平均，得 $W_h$。选 $\epsilon$ 使各轴横穿符号不变。因宏观场的三向投影分别沿自身方向非减，$\Sigma:\nabla W_h\ge0$。用 $\operatorname{div}\Sigma=0$ 得
$$
                 -\int W_h\cdot d\Sigma\,\nabla\chi_r\ge0 .       \tag{5}
$$
由 [StarTrace (3)](StarTrace.md)，半径 $2r$ 小球内六线以外的应力迹为 $o(r)$。对某一晶向，即使有其他轴，该晶向在另外两条轴上也无质量，由相应法向分量对高度绝对连续。故 (5) 中只读各自直线，损失 $o_r(1)$，对 $h$ 一致。

先使 $h\downarrow0$。在每一直线上 $e\cdot W_h/s$ 按 $dx$ 局部 $L^1$ 趋于 $U_e^{\sigma(e,v)}$。这是两侧强迹及一维平移连续性，切向附加平移为 $O(h)$。可乘有界直线荷载密度。再使 $r\downarrow0$，由 $\int_0^\infty-\chi'=1$ 和单侧值，得 $s\sum R_e^{\sigma(e,v)}\ge0$。用 $\sum Z_e=0$ 即 (2)。

改用中心对称的核，不作平移。对 (5) 首先令平滑尺度趋零，沿取到 $\mathcal M$ 的子列，左边为 $\mathcal M(\chi_r)$。在线上的读数改成两侧各一半。再使 $r\downarrow0$，得到 (3) 的等式。

## 3. 平移方向平行一条轴

此时不把位移在两个空间维度上平滑。令 $v$ 为该轴的任一正反单位方向。在原三角格上取整数 $j$ 从 $\lceil hm\rceil$ 到 $\lfloor2hm\rfloor$，等权平均
$$
                          \bar W_i=\operatorname{avg}_j W_{i+jv}.
$$
下标用格距一的参考点。先固定 $0<h<r/10$。设 $m$ 已充分大，在两倍半径以外另留同阶缓冲。以 $\chi_r\bar W$ 测真实平衡，$\chi_r$ 可在参考坐标除以 $m$ 后读。对每条内接触，平均位移差在参考方向的投影至少 $-C g$，因为每个平移副本有真实分离。换成实际方向也只费 $C g$。内接触的荷载和为 $O(mr)$，由局部截力界逐列或逐排相加。因体力总模 $o(1)$，得到
$$
    -{1\over m}\sum_{f}l_f(e_f\cdot\nabla\chi_r)
                       (e_f\cdot\bar W_{i(f)})
                   \ \ge\ -C r-o_m(1).                           \tag{6}
$$
$e_f\in\mathcal E$ 是所属参考轴，$\nabla\chi_r$ 在参考中点除以 $m$ 处读，$i(f)$ 为沿 $e_f$ 的始端。实际方向及差商的误差在固定 $r,h$ 时为 $o_m(1)$。用始端读时把内部差乘终端的 $\chi_r$，无需证明 $\bar W$ 在原接触上给等式。

**平行组。** 用 [RowFilters (6)](RowFilters.md) 在旋转后的稍大方块，$R\asymp rm$，取振幅半径 $\lceil2hm\rceil+1$。把该组 $e_f\cdot\bar W_{i(f)}$ 换回**真实** $e_f\cdot W_{i(f)}$，(6) 左边的误差至多
$$
                          C(h+1/m)/r .                            \tag{7}
$$
因此该组在先 $m\to\infty$、再 $h\downarrow0$ 后保留真实标记。再令 $r\downarrow0$，由 StarMarks (3) 其贡献为 $s Z_e$。

**横穿组。** 对任一 $e\not\parallel v$，(6) 中相应和在 $m\to\infty$ 时趋于
$$
       -\int(e\cdot\nabla\chi_r)(X)
           \left(\frac1h\int_h^{2h}e\cdot W(X+t v)\,dt\right)
                                                    d\tau_e(X). \tag{8}
$$
为严谨，先将取样场换成连续场。无标记力测度的弱收敛和一致黎曼和给此式。对原场的误差，固定一个平移后的格位 $k$，为它供样的接触始端都在过 $k$ 的同一条 $v$ 向格线上。这些 $e$ 接触同向横穿其旁的同一排隙，故荷载和为 $O(1)$。计入 $1/m$ 和平均权后，单格位的权至多 $C/(hm^2)$，导数另乘 $C/r$。所以固定 $r,h$ 时可以用局部强 $L^1$ 逼近。连续极限中 $\tau_e$ 沿垂直于 $v$ 的投影有界密度，由该法向的截力界及 $|\det(e,v)|=\alpha$；再沿 $v$ 平均后的二维权密度为 $O(1/h)$，同一逼近也适用于右边。这证明 (8)，没有在奇异力下直接用强 $L^1$ 收敛。

按第 2 节在 (8) 只保留直线，损失 $o_r(1)$。对该线上读数先使 $h\downarrow0$，非零法向速度和强迹仍给相应一侧。令 $r\downarrow0$，(6)–(8) 给
$$
        Z_{e\parallel v}+\sum_{e\not\parallel v} R_e^{\sigma(e,v)}
                     \ge0 .
$$
这就是缺少平行组的 (2)，不能由仅对一般方向取 (5) 后直接令方向趋平行得到。

## 4. 合计

对平行方向和其反向的 (2) 取均值，得 $K_e+K_f\le0$。若有一个 $K_e$ 为正，其余两个各不大于 $-K_e$，故 $K_e\le C(P)$，总绝对值不超过 $3C(P)$。对一般方向及其反向的 (2)，有
$$
              |T_0-T_1-T_2|,\quad |T_0+T_1-T_2|,
                      \quad |T_0+T_1+T_2|\ \le C(P).
$$
这里用角度依次在三段 $(0,60)$、$(60,120)$、$(120,180)$ 度的方向。两两相减或相加知每个 $|T_e|\le C(P)$。最后 $\max_\sigma|D_e^\sigma|=|K_e|+|T_e|$。先对有限个点求和，再取上确界得 (4)。$\square$

**范围。** (4) 能合计一切交叉点的一阶矩差。它控制的是同一轴两臂之差，不能直接控制 [LocalChords (1)](LocalChords.md) 的单边正部。尤其同一臂上分散的正负偏差也可在一阶矩相消。

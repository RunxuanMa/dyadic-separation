
# 截力原子一定接到原尺度的直线

在一个内点把应力放大，极限会沿六条半射线。这件事本身不足以说明原应力在这六条线上的限制有正质量。这里证明更强的结论。每一臂的强度就是原尺度的直线密度的单侧值，在小球内丢掉六条直线以外的全部力仅损失 $o(r)$。允许无穷多次换向，允许附近有稠密的其他原子。本篇只用极限应力。实际受力标记见 [StarMarks](StarMarks.md)。

## 1. 定理

在平面开集有局部有限的对称张量测度
$$
           \operatorname{div}\Sigma=0,\qquad
           \Sigma=\sum_{e\in\mathcal E}e\otimes e\,\tau_e,
     \qquad \mathcal E=\{(1,0),(1/2,\alpha),(-1/2,\alpha)\},
             \quad\alpha=\sqrt3/2,\quad \tau_e\ge0 .               \tag{1}
$$
记 $\tau_{-e}=\tau_e$，$\mu=\operatorname{tr}\Sigma$。这是 [LinePower §1](LinePower.md) 中央开带孔外的极限。坐标用单位方形的欧氏长度。固定**任意**内点 $z$，用 $d\in\mathcal E\cup(-\mathcal E)$。下文沿 $d$ 取切向 $x$、垂直方向取 $y$，原点为 $z$。令 $\Lambda_y$ 是 $\Sigma_{yy}$ 按高度的截力，取弱连续版本。

**定理 1。** 沿 $x$ 轴有 $\tau_d|_{\{y=0\}}=f(x)\,dx$，$f\in BV_{\rm loc}$，且
$$
      |Df|\le {2\over\sqrt3}\Lambda_0,\qquad
           c_d:= f(0+) \ \ge 0 .                                 \tag{2}
$$
$c_d$ 按各自的朝外方向定义。写 $T_r(X)=(X-z)/r$。则
$$
 \boxed{\quad
    r^{-1}(T_r)_\#\Sigma
         \longrightarrow \sum_d c_d\,d\otimes d\,
                         \mathcal H^1|_{\mathbb R_+d}
         \quad\text{在每个有界球内按全变差}. \quad}              \tag{3}
$$
尤其
$$
       \sum_d c_d d=0,\qquad
       \Lambda_0(\{0\})=\sum_{d_y>0} c_d d_y
                        =\sum_{d_y<0}c_d |d_y| .                  \tag{4}
$$
这里 $d_y$ 在同一固定坐标中读。因而横截口有正原子时，原尺度上至少有一条上斜臂和一条下斜臂，各在线上某段 $0<x<b$ 有正的密度下界。原尺度上的实际格排仍可能不止一排。

## 2. 窄条的横向通量

固定第一个坐标系。令 $P=\Sigma_{xx},\ Q=\Sigma_{yy},\ T=\Sigma_{xy}$，$s=\sqrt3$。逐个晶向有
$$
                     |T|\le Q/s,\qquad |T|\le sP .               \tag{5}
$$
由 $\partial_y Q=-\partial_x T$，有 $Q=dy\,\Lambda_y(dx)$。说明一下对一般 (1) 的推导。对光滑紧支 $\phi(x)$，$Q$ 乘 $\phi$ 投到 $y$ 轴的测度有测度导数，故有局部 BV 密度。用一组非负截断耗尽及测度分解得到所述分解，局部质量有共同界。再用 (5) 知此密度对每个 $\phi$ 有局部 Lipschitz 代表，给出全高度的弱连续版本。对 $P$ 同理，有 $P=dx\,P_x(dy)$。下文窗口都留内缓冲。

还有有限速度界
$$
            \Lambda_y([a,b])\le
                 \Lambda_0([a-|y|/s,b+|y|/s]).                   \tag{6}
$$
例如 $y>0$ 时，取从闭区间向外逐渐降到零的光滑逼近，随高度从 $0$ 走到 $y$ 时使两端以速度 $1/s$ 收入，使测试满足 $\phi_t+|\phi_x|/s\le0$。可用到区间的距离加 $(t-y)/s$ 的非增截断，取光滑卷积后由凸性保留不等式。平衡给测试积分非增，逼近得 (6)。$y<0$ 反向。对 $P_x$ 有速度 $s$ 的对应界。

取 $0\le\psi\le1$ 光滑紧支于 $(-1,1)$，$\psi(0)=1,\ \int|\psi'|=2$。令 $m_h(x)=P_x(\psi(y/h))$。由 $\partial_x P=-\partial_y T$，对 $a<b$ 有
$$
 \begin{split}
 |D m_h|((a,b))
    &\le {1\over s}\int h^{-1}|\psi'(y/h)|
                                     \Lambda_y((a,b))\,dy\\
    &\le {2\over s}\Lambda_0([a-h/s,b+h/s]).                      \tag{7}
 \end{split}
$$
$m_h$ 连续，故端点差也受此式控制。逐点 $m_h(x)\to P_x(\{0\})$。因 $Q$ 对一条水平线无质量，非水平力在那里都消失，$P_x(\{0\})$ 几乎处处等于所求的 $f$。局部有界收敛及 (7) 给 (2) 的变差界，开区间从内部穷竭以排除端点。

## 3. 先取弱极限

为便于核对，给出平稳一维测度的径向单调公式。在 $z=0$ 写 $r=|X|,\ \omega=X/r$。用向量场 $X\chi(|X|)$ 测试 (1)，得
$$
         \int\chi\,d\mu+\int r\chi'\,\omega^T d\Sigma\,\omega=0 .
$$
$P,Q$ 的分解已排除点质量。若 $M(t)=\mu(B_t)$，则对几乎处处的端半径 $0<a<b$，
$$
      {M(b)\over b}-{M(a)\over a}
        =\int_{a<|X|<b}{1\over |X|}
                \sum_{e\in\mathcal E}(1-(\omega\cdot e)^2)\,d\tau_e .
                                                                    \tag{8}
$$
取 $\chi=(1/\max(a,r)-1/b)_+$，光滑逼近即可。故 $M(t)/t$ 随 $t\downarrow0$ 有有限极限，开球版本可从左取极限。

任取 $r\downarrow0$ 的子列，可对 $r^{-1}(T_r)_\#\tau_e$ 取局部弱极限。在任意避开原点的闭环带用 (8)，扩大两边至非例外半径，得每个极限都只能沿自身方向的直径。原点无质量，因 $M(t)\le Ct$。极限仍有零散度，故在每条开半射线上密度常数，记为 $\tilde c_d$，且 $\sum_d\tilde c_d d=0$。

## 4. 再把臂缩回原直线

这一步防止在越来越薄但离开直线的管里藏力。沿上述子列令 $h=r$，对 $2h<x<3h$ 平均 $m_h$。弱极限给出
$$
           \lim_{h\to0} {1\over h}\int_{2h}^{3h}m_h(x)\,dx
                 =\tilde c_{(1,0)} .                             \tag{9}
$$
因为另两斜向在该矩形外，竖边不带极限质量。固定小的 $b>0$。对 $3h<b$，由 (7) 得
$$
 \left| {1\over h}\int_{2h}^{3h}m_h(x)\,dx-m_h(b)\right|
                      \le {2\over s}\Lambda_0((0,2b]).
$$
**右端不含原点。** 先使 $h\to0$，再取 $b\downarrow0$ 经过 $P_b(\{0\})=f(b)$ 的普通点。得到 $\tilde c_{(1,0)}=c_{(1,0)}$。转动坐标即可识别所有臂。由于每条线上本来的密度有单侧 BV 迹，缩放其限制已在全变差下趋于这些射线。总迹收敛且非负，六线以外的质量在每个有界球内趋零，从而得 (3)。

最后在高度 $0<y<r$ 平均 $\Lambda_y([-2r,2r])$。由 (6) 及反向同式，每一项介于 $\Lambda_0(\{0\})$ 与 $\Lambda_0([-3r,3r])$ 之间。按 (3) 求平均极限给 (4)，下侧同理。$\square$

**限制。** 零散度在此针对归一化体力消失后的极限。星形的平衡只约束同点各方向的合力，不规定由哪条格线接给哪条格线。只在固定开集内取极限，穿孔或穿墙要另行证明。

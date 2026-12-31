
# 三组力臂的正负超出量，共用一笔宏观功

[LocalChords (2)](LocalChords.md) 给每条线留了一笔 $6B\Lambda_a$，即使另一组压力很小，经过它的同一批力仍可能在许多线上反复计入。这里把这些项换成可以在**三族直线、任意多个交叉点**上合计的费用。用的是实际受力分布的正部和负部，不只是一阶矩。结论在同一构型序列的内区成立，不把不同间距的最优者放进同一笔预算。

## 1. 结论

沿用 [StarShift (1)–(3)](StarShift.md) 的条件和记号。每条轴 $e$ 取正向坐标 $x$，原点 $P$ 是内点。两侧宏观迹给
$$
     C(x)=\max(U_e^+,U_e^-),\qquad c(x)=\min(U_e^+,U_e^-).
$$
用 [StarMarks (1)](StarMarks.md) 的全部荷载标记定义
$$
        X(x)=s\int(z-C(x))_+\,d\gamma_x,\qquad
        Y(x)=s\int(c(x)-z)_+\,d\gamma_x .
$$
$X$ 就是 LocalChords 的 $\Phi$，$Y$ 是反向的同一量。两者均局部 BV。读 $X_R=X(0+),\,X_L=X(0-)$，$Y_R,Y_L$ 同理。$c_e,c_{-e}$ 仍指右臂、左臂的强度。取 $\lambda=\Lambda(\{P\})$ 为本轴的法向截力原子。定义
$$
 \begin{split}
        I&=X_R-X_L,\qquad J=Y_L-Y_R,\\
        a&={2\lambda\over s c_e}X_R,\qquad
        b={2\lambda\over s c_{-e}}Y_L,\\
        S_e^{\,d}
            &=-s\sum_{f\in\mathcal E,\ f\ne e}
                   D_f^{\operatorname{sgn}\det(f,d)},\quad d=e,-e .
 \end{split}                                                       \tag{1}
$$
分母为零的项取零。$I,J$ 各按自己的传播方向读，$J$ 不是目标函数的跳数。$S_e^{\,d}\ge0$ 由 StarShift，也可由下证。

**定理 1。** 逐内点、逐轴有
$$
       \boxed{\quad
          (I+a)_++J_+\le S_e^{\,e},\qquad
              I_++(J+b)_+\le S_e^{\,-e} .\quad}                   \tag{2}
$$
取 $\mathcal M$ 为 StarShift 使用的宏观功。任意相对紧 Borel 集 $A$ 有
$$
 \boxed{\quad
 \sum_{P\in A}\sum_{e\in\mathcal E}
   \frac{(I+a)_++I_++(J+b)_++J_+}{2}
                         \ \le\ 2\mathcal M_{\rm atom}(A) .\quad} \tag{3}
$$
特别可在左边只保留所有 $I_++J_+$。无须预先列出所有受力线或规定每条线可转向多少次。$a,b$ 包含新外出的异常投影，在自身臂力很小时也保留其与截力的比值。

## 2. 原子的两个斜向读数

以下固定一条轴，转成水平。$M_-$、$M_+$ 是 [UnequalCuts §2](UnequalCuts.md) 的下、上口有号截力。它们由穿口的实际竖力乘上行斜号 $\varepsilon$ 得到。记 $m_\pm=M_\pm(\{P\})$。若 $d$ 为四个斜臂之一，写 $d=\pm(\varepsilon_d/2,\alpha)$，按上下选择整体符号。则
$$
        m_\pm=\alpha\sum_{\pm d_y>0}\varepsilon_d c_d,\qquad
           \lambda=\alpha\sum_{d_y>0} c_d
                  =\alpha\sum_{d_y<0} c_d .                      \tag{4}
$$

说明取迹问题。对紧支光滑 $\psi(x)$，$\langle\Sigma_{xy}(\cdot,y),\psi\rangle$ 的分布导数为 $\langle\Sigma_{xx},\psi'\rangle$，故有左右迹。$M_\pm$ 对应于此量乘 $s$ 的左右迹。确实先在距本线 $\eta$ 至 $2\eta$ 的一侧按排隙平均，固定 $\eta$ 时由应力极限得到该区的高度平均。每条穿隙斜边有 $s d_{f,x}/d_{f,y}=\varepsilon_f+O(g)$，竖高为 $\alpha+O(g)$ 个物理单位，水平边的混合量在固定条带内趋零。端排误差是 $O_\eta(1/m)$。再令 $\eta\downarrow0$，由 UnequalCuts (4) 得同侧口极限。

取 $\psi(x/r)$ 支撑于 $|x|<2r$，在 $|x|\le r$ 为一。以上侧为例，将 $0+$ 迹换成 $0<y<\delta r$ 的平均，误差至多
$$
     C r^{-1}\Sigma_{xx}(\{|x|\le2r,\ 0<y\le\delta r\})
                         \le C'\delta+o_r(1).
$$
由 [StarTrace (3)](StarTrace.md) 得末式，水平线已排除。固定 $0<\delta<1$，先使 $r\to0$，平均值按四条斜臂直接计算，再令 $\delta\to0$ 即得 $m_+$。下侧同理。$\lambda$ 用该文 (4)。中间只在离线区使用混合分量，未把两口的有号读数认作相同。

对宏观场取本线的两侧迹 $(U^\pm,V^\pm)$，均用水平正向。以下 $d=e$ 对应 $x\downarrow0$，$d=-e$ 对应 $x\uparrow0$，记为 $x\to0_d$。用 $\sigma(f,d)=\operatorname{sgn}\det(f,d)$。有
$$
 \operatorname*{ess\,limsup}_{x\to0_d}
 \left\{ \lambda(V^+-V^-)(x)+m_+ U^+(x)-m_- U^-(x) \right\}
      \ \le\ s\sum_{f\ne e}R_f^{\sigma(f,d)} .                    \tag{5}
$$
右端仍用全局三正向，换一条轴的正向会交换两臂且交换法向号，所读的值不变。

事实上对上斜单位向量 $w=(\varepsilon/2,\alpha)$，在 $(x,0)$ 向上侧读
$\alpha(V^++\varepsilon U^+)$，等于 $w\cdot W$ 的上行起点迹。沿 $w$ 的投影非减，故它至多是从 $(x,0)$ 沿 $w$ 走距离 $t\in[\eta,2\eta]$ 的平均投影。起点迹的识别也可先对 $x$ 作局部 $L^1$ 极限，切向平移趋零，单调线族的右迹存在。固定 $\eta$，令 $x\to0_d$，该平均值按 $w$ 轴的单侧强迹收敛到相应侧的线上平均。法向偏移为 $x\det(w,e)$，切向区间的偏移趋零。再令 $\eta\downarrow0$，得该臂朝外的单侧常规值乘 $s$。下侧用朝外向量 $-w$，读 $-\alpha(V^-+\varepsilon U^-)$ 并作同样上界。乘各 $c_{\pm w}$ 相加，用 (4) 得 (5)。不需要假设 $V^\pm$ 自身在 $P$ 有左右极限。

## 3. 同时截上、下两端

任选 $i,j\in\{0,1\}$，取
$$
         k(x,z)=z-i(z-C(x))_++j(c(x)-z)_+ .
$$
它对 $z$ 非减、$1$-Lipschitz，对两个阈值非减，且 $k(x,U^\pm)=U^\pm$。令 $F_k=s\int k(x,z)\,d\gamma_x$。以 $[F_k]_P$ 记右减左，有
$$
                      [F_k]_P=s Z_e-i I-j J.                    \tag{6}
$$

选 [LocalChords §2](LocalChords.md) 的有限表 $\mathcal K_N$，包括两端口。还可预先加入任意固定有限数目的排。用 $U_l$ 记各表排的水平极限，按实际排号从下至上。令
$$
              T_{k,N}(x)=\sum_{l,l'\ {\rm 表上相继}}
                     |k(x,U_{l'})-k(x,U_l)|.
$$
用右迹或左迹时整张表按同一侧取值。由 [LoadQuantiles (2)](LoadQuantiles.md) 有 $\sum|U_{l'}-U_l|\le V^+-V^-$，按 $dx$ 几乎处处。每个被截的正部或负部在两端均为零；在相继的一对读数间，原差的绝对值等于截后差及删去的两部分差的绝对值之和。因此
$$
 \begin{split}
       T_{k,N}(x) \le {}& (V^+-V^-)(x)\\
            &-2i\max_{l\in\mathcal K_N}(U_l-C)_+
             -2j\max_{l\in\mathcal K_N}(c-U_l)_+ .
 \end{split}                                                       \tag{7}
$$

令 $T_{k,N}(0_d)$ 及 $U^\pm(0_d)$ 取指定单侧值。插值水平平衡给
$$
    [F_k]_P\ \ge\ m_- U^-(0_d)-m_+ U^+(0_d)
                         -\lambda\limsup_N T_{k,N}(0_d).          \tag{8}
$$
为说明 (8) 在原子处的方向，先对固定表读 [LocalChords (7)](LocalChords.md) 第二式，卷积从所选一侧作。两阈值一起用同一核，仍保持 $c\le C$。$k$ 可以对 $z$ 用光滑核作卷积，仍对两个阈值非减且在 $z$ 上斜率介于零和一之间。口上先读平滑值，最后趋于 $U^\pm$。因此随 $x$ 变化的项 $D_k$ 的负部至多 $p\,dx+\xi_N$，$\|\xi_N\|\to0$，同该文 (8) 的不分排版本。若只需此界，也可将每个弦中的 $k$ 取分段仿射再作光滑逼近。

路径上的 $\sum\varepsilon\Delta k$ 绝对值至多 $T_{k,N}$，因为弦内线性插值后再用 $k$，在一弦上单调。端口的两项分别按 $M_-,M_+$ 计。转换到路径配对标签再取单侧卷积极限的次序如 [ChordBalance §4](ChordBalance.md)，先固定光滑测试，用有限条弦的总变差消去位置误差，再作极限。故在 $P$ 的下界正是 (8) 右端的固定表版本，另有趋零的 $\xi_N$。在 $P$ 以外，该负项由 $4B\Lambda$ 统一控制。严格说可用 $0\le\psi\le1$、在 $P$ 为一的内紧支测试，保留原子项，其余负项收 $4B\int_{x\ne0}\psi\,d\Lambda+\int\psi p\,dx+\|\xi_N\|$。按 LoadQuantiles (3) 令 $N\to\infty$，再缩测试支撑到 $P$ 即得 (8)。这允许其他原子趋近 $P$，也不要求 $D_k$ 的正部逐点收敛。

## 4. 只从朝外一边选一个实际排

在右侧若 $c_e>0$，可预先加入一个排使
$$
             (U_l(0+)-C(0+))_+\ge {X_R\over s c_e}.               \tag{9}
$$
为此取右臂标记 $\gamma_e^P$ 的支撑最大值 $z_*$。由 StarMarks (3)，可选 $x_m\downarrow0$ 附近的实际受力横边，其标记趋于 $z_*$，法向距离趋零。具体取 $r\downarrow0$ 的臂段 $r<x<2r$，在半径 $O(r)$ 的小邻域内以标记开区间取样，先在极限测度上由正质量保证，再用弱收敛选实际边，对角化即可。可让所用排包在取到整条线限制的慢缩带内。沿该排向右每步至多下降 $C_0/m$，由分离。取该排序列的局部强 $L^1$ 极限有 $U_l(x)\ge z_*-C_0 x$ 于几乎处处 $x>0$，故 $U_l(0+)\ge z_*$，得 (9)。左侧用最小值并向左走，得可同时加入的一排满足
$$
           (c(0-)-U_l(0-))_+\ge {Y_L\over s c_{-e}}\quad(c_{-e}>0).
$$
**只用朝外的符号。** 右臂有低标记时沿同一排向右可能立即上跳，以上理由不能给该排右迹的上界。

对 $d=e$，在 (7) 只保留右臂的 (9)，乘 $\lambda$，与 (5)、(8) 合用，得
$$
                i(I+a)+jJ
                      \le s Z_e+s\sum_{f\ne e}R_f^{\sigma(f,e)}
                      = S_e^{\,e}.
$$
最后等式用 $\sum Z_f=0$。对 $d=-e$ 同理得 $iI+j(J+b)\le S_e^{\,-e}$。每边各自最大化 $i,j$ 得 (2)。最后
$$
   \sum_{e\in\mathcal E}\frac{S_e^{\,e}+S_e^{\,-e}}2
                   =-2s\sum_f K_f=2\mathcal M(\{P\}) .
$$
先对有限集相加，取上确界得 (3)。为每点单独取辅助子列不影响结果，因所用两边全由已固定的极限测度和强迹给出。$\square$

**剩余问题。** (3) 的 $\mathcal M$ 是常规位移在极限应力上的功。它的原子尚未排除。真实接触功 $\mathcal P$ 无原子并不推出 $\mathcal M$ 无原子。还要处理内区的边界通量。这是同一组点、同一间距序列下的合计界，不能直接在多个物理窗口之间共享。

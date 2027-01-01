# 沿两组受力线分别传递正、负超出量

依赖 [SameSide](SameSide.md) 的 (S)、[SideChords](../bulk-jumps/proofs/SideChords.md) 的 (1) 及 [AxisFlux](../bulk-jumps/proofs/AxisFlux.md) 的 (3)。范围是同一条高压序列、同一实际平衡、同一个开内区。以下各个正部都按位移标记逐份取，最后才按荷载积分。这个区别使两个方向可以分开使用积分因子。

## 1. 没有内部点源的两个不等式

选两种相差 $60^\circ$ 的有向晶向 $A,B$，$H=A-B$ 指向右，$y$ 是垂直 $H$ 的向上坐标，故 $\nabla y\cdot f=\alpha=\sqrt3/2$ 对 $f=A,B$ 都成立。固定一个共同法向侧，以下取右侧。对每条有自身轴力的线 $L$，以 $f_L$ 记录其正向，$dx_L$ 为线长。沿线取 $C_L=U^-_L$。用 SideChords 的

$$
 X_L=s\int(z-C_L)_+\,d\gamma_x,\qquad
 Y_L=s\int(C_L-z)_+\,d\gamma_x,\qquad
 p_{>,L}+p_{<,L}=p_L\quad\text{几乎处处}.
$$

在相对紧区内取共同常数 $h=4B_0\beta$，$B_0$ 是略大邻域内该文的位移界。定义
$$
 \mathbf V_+=\sum_L f_L X_L\,dx_L,\qquad
 \mathbf V_-=\sum_L(-f_L)Y_L\,dx_L,\qquad
 \lambda_+=\sum_L X_L\,dx_L,\qquad \lambda_-=\sum_L Y_L\,dx_L,
$$
$$
 \Pi_+=\sum_Lp_{>,L}\,dx_L,\qquad \Pi_-=\sum_Lp_{<,L}\,dx_L .
$$
**定理 1。** 作为局部测度，
$$
 \operatorname{div}\mathbf V_\pm+\Pi_\pm\le h\lambda_\pm . \tag{1}
$$
因此
$$
 \boxed{\quad
 \operatorname{div}(e^{\mp hy/\alpha}\mathbf V_\pm)+
                 e^{\mp hy/\alpha}\Pi_\pm\le0.\quad} \tag{2}
$$
也可把 $hy/\alpha$ 改为任意沿两种正向导数均至少为 $h$ 的光滑函数。

**证明。** AxisFlux (3) 给线导数的局部总变差可和性。逐线的非原子部分由 SideChords (1) 控制，包含其奇异连续部分。原子处先把同一点的两种线导数相加。(S) 给 $[X_A]+[X_B]\le0$，其中跳差为正向的出减入；缺线补零。将上行反向，保持几何上同一侧，原标记和阈值同时取负，故也有 $-[Y_A]-[Y_B]\le0$。这些不等式允许原子稠密。线长测度没有原子，得到 (1)。再用 $\nabla y\cdot\mathbf V_\pm=\pm\alpha\lambda_\pm$ 即得 (2)。$\square$

## 2. 开条带

设 $a<y<b$，$h$ 统一有界，且 (1) 可以在横向积分时不漏正的侧边输入。例如各闭子带上的相关支撑在工作区的紧子集中，或有独立验证的侧边无输入条件。写

$$
 x(y)=\sum_L X_L(L\cap\{y\}),\qquad
 z(y)=\sum_L Y_L(L\cap\{y\}),\qquad
 r_\pm(y)=\frac1\alpha\sum_L p_{\gtrless,L}(L\cap\{y\}).
$$

取可测代表，未交者记零，$+$ 用 $>$，$-$ 用 $<$。在内闭子带要求通量、吸收可积，两个入流端有有限单侧极限。由 $dx_L=dy/\alpha$，在分布意义
$$
 x'+r_+\le(h/\alpha)x,\qquad -z'+r_-\le(h/\alpha)z .
$$
特别 $x,z$ 局部有界变差。记 $k=h/\alpha$。对内点的相应单侧代表有
$$
 e^{-k(y-a)}x(y+)+\int_a^y e^{-k(t-a)}r_+(t)\,dt\le x(a+),
$$
$$
 e^{-k(b-y)}z(y-)+\int_y^b e^{-k(b-t)}r_-(t)\,dt\le z(b-).
$$
由此
$$
 \boxed{\quad (\Pi_++\Pi_-)(a<y<b)
      \le e^{k(b-a)}\big[x(a+)+z(b-)\big].\quad} \tag{3}
$$
单个入流为零就使对应的单侧超出量、吸收恒为零。同时为零则两晶向在该带内的实际接触功归零。没有对带宽或固定错配另设小量条件。若有沿高度变化的可积系数，则换成对应的积分因子。

**与 [TailFlux](../bulk-jumps/proofs/TailFlux.md) 的接口。** 这里需要入口的逐份正部为零。按名次累计后，所有末段的有号和都不为正，仍可能有中间的个别份为正。故不能在这里直接使用 $X^*(a+)=0$ 替换 $x(a+)=0$。另一方面，如果两端有按荷载的投影收敛到所取侧迹，则满足这里的入流条件。式 (3) 也控制虽不消失但很小的入流。两种读数各有适用条件。

## 3. 一个不需要数交叉点的局部推论

若某内开区已知 $A,B$ 两种方向的 $X,Y$ 均为零，且取的是上文右侧，则水平 $H$ 方向以自己的右侧（下侧）作阈值时，同样有
$$
 D_H X_H+p_{>,H}\,dx_H\le h X_H\,dx_H,\qquad
 -D_H Y_H+p_{<,H}\,dx_H\le h Y_H\,dx_H. \tag{4}
$$
确实用相邻的 $H,A$，它们的法向负侧在 $A$ 上正是前面所用的同一侧。$A$ 上为零的 BV 函数其两个单侧极限都为零。于是每一条水平线自己的所有导数原子逐个满足所需符号。非原子部分照用 SideChords。若所有这些水平段分别在左端 $X_H$ 入流为零、右端 $Y_H$ 入流为零，则第三向的实际接触功也全为零。这里可在一翼把坐标反射后再用，始终以从近墙向孔的方向为水平正向。

本篇的条带条件尚需在竖墙、孔边、完整排过渡处分别验证。局部传播本身不判断不同参数的全局最优解能否全部连续换形。

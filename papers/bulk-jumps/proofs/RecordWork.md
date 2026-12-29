# 斜切点邻域的排内极值和实际弯折功

[TangentCuts](TangentCuts.md) 在孔边四个斜切点控制法向截力。沿切线的力仍可很大。本篇估计这股力乘以一类实际弯折的平方。使用一个斜向位移投影，在每排取单侧最大值。新极值只会在相应符号的实际弯折上出现。为允许缺标号，把所有遇盘的斜线同时压低，再把过渡的误差按穿过斜条的切向力计费。

## 1. 结论

用 TangentCuts §1 的实际全局最优者与非负平衡，限定 $d=O(1)$。取四个斜切点中任一个，原点平移到切点。第一轴沿切线，第二轴沿外法向，暂用单位方形长度 $\xi,\nu$。固定 $0<c<C$、$0<\zeta<1/10$，取
$$
    m^{-1/4}\le r\le m^{-\zeta},\qquad
    |\xi|\le C r,\quad cr\le\nu\le Cr,\quad
    R=m r,\qquad A=\frac{C_*}{m r^2}.                              \tag{1}
$$
$C_*$ 是足够大的固定数。以下用物理长度 $(x,y)$，各轴的正负号可以独立选取，方块 (1) 随轴的反射一起变换。参考格在此系下仍为三角格。取常数 $x_0,y_0$，把格位及实点写成
$$
  (x_0+q-j/2,\ y_0+\alpha j),\qquad
  (x_0+q-j/2+U_j(q),\ y_0+\alpha j+V_j(q)),\qquad j,q\in\mathbb Z .
$$
$j$ 是排号。向左上的晶线保持 $q$ 不变。记 $s=\sqrt3,\ Q=V-U/s$。

在定倍加大的区域，只要 $\nu\ge cr/2$，都用 [MovingDisks](MovingDisks.md) 的完整实际标号，允许总物理半径 $B\le C' m^{1/200}/r$ 的例外圆盘，取固定厚度缓冲。无例外处称干净，$|U|+|V|\le A$。各轴选定后可去掉总共至多 $C' B m^{1/3}=o(R)$ 个整数 $q$，称为保留集合的补集。下面的估计允许同时使用同一保留集合和所有长度参数
$$
        1\le\rho\le m^{1/12},\qquad D=\lceil R/\rho\rceil .
$$
对 (1) 中干净实际排内的**单位接触** $(q-1,j)\to(q,j)$，且 $q$ 保留，定义
$$
  \mathcal R_j(q)=
       \left[ Q_j(q)-
           \max_{\substack{1\le i\le D\\(q-i,j)\ \mathrm{干净}}}
                                      Q_j(q-i)\right]_+ .          \tag{2}
$$
把 (1) 沿切线两端加宽 $3R$ 个物理单位足以取到比较点，集合非空。计算 (2) 时也计入干净但不保留的前驱。

**定理 1**　四种轴向选择分别满足
$$
 \boxed{\qquad
      \sum_e l_e\mathcal R_j(q)^2
           \le C'\left(\frac{\rho M}{m}+m^{-1-1/16}Y\right).
       \qquad}                                                    \tag{3}
$$
这里 $M=m^2\max |f_i|,\ Y=B_y+F$ 沿用原方形的力，$B_y$ 是原上墙力。特别地，$M\le C'$、$B_y\to\infty$ 时，对 $\rho=o(B_y)$，左边为 $o(gY)$。若某边满足 $\mathcal R_j(q)\ge\gamma |d_{e,y}|$，其中 $\gamma>0$ 固定，结论也适用于这些边的实际弯折功 $\sum l_e d_{e,y}^2$。反射任一轴的作用是可以分别从两端、对两种弯折方向使用这个检验。$q$ 的例外不表示这些斜线上面的力也小。

本文的估计针对单侧新极值。特别是在一个 $D$ 长的区间内有多个局部峰谷时，不能把某条边的 $\mathcal R$ 自动替换为其真实高度差。

## 2. 切向位移的排平方和

工作区在 (1) 的切向两侧各加宽足够大的固定倍 $R$，并把原法向条件放宽为 $cr/2\le\nu\le 2(C+1)r$。其中可多取固定物理缓冲而仍离孔有 $c'r$ 余量。以下工作区还可在切向扩大一个只依赖原有常数的倍数，以便在指定的整个 $q$ 区间和各排上用同一记号。所有截线沿切向传递的切向力至多 $C'Y$，沿法向传递的法向力至多
$$
          Z=C'\left(M r^2+\frac{L}{m^2 r^3}Y\right),\qquad L=\log(2m).
                                                                    \tag{4}
$$
首项指 $x$ 为常数的截线，第二项指 $y$ 为常数的截线。用 TangentCuts (1) 及其局部预备界，必要时把 $r$ 增大一个固定倍数以满足 $(d/m)^{1/4}$ 的下限，上限改用稍小的 $\zeta$。本工作区的体力模之和至多 $C'Mr^2$。

对每排在工作区的干净格位取 $s_j=\sup |U|$，无点为零。我们有
$$
       \sum_j s_j\le C'\left(r+BA+\frac{L}{m r^3}\right)=O(1),
       \qquad\sum_j s_j^2\le C'A .                               \tag{5}
$$
为证此式，沿切向把各排直线向两端延长到离切点固定小距离的两外段，整个延长段仍在方形内。支撑半平面保证离孔不小于 $c'r$，两端外段离孔则有固定正余量。用两种余量的 MovingDisks 各取一组盘，取并仍有声明的 $B$ 界。固定余量版本在外段给 $C'/m$ 的位移，标号由唯一最近性及共同格相容。去掉遇盘的 $O(B)$ 排，余下的每排都有两端控制。每条横向格邻分离给 $\Delta U\ge-|\Delta(U,V)|^2/2$。由 [RowIslands (5)](RowIslands.md)（等价地，MovingDisks (3) 乘两倍位移界），全部盘外格邻的平方差和至多 $C'L/(m r^3)$。从两端分别相加就给出 (5)，被去掉的排只在干净处按 $A$ 计。横、竖两轴反射都不影响证明。

## 3. 遇盘的斜线及最大值

令 $w=\lceil m^{1/3}\rceil$，取工作区所遇各盘在 $x+y/s-x_0-y_0/s$ 上的投影并各加宽二十，记其并为 $\mathcal D$。令
$$
       \beta(q)=\min\left(1,\frac{\operatorname{dist}(q,\mathcal D)}{w}\right)
$$
（无盘时取一）。保留 $\beta(q)=1$ 的列。过渡斜条由 $\mathcal D$ 再加宽 $w+10$ 给出，其总宽至多 $C' B w$。只要 $\beta(q)>0$，有关格位必须干净。构造下述表时取覆盖整个测试支撑和所需 $D$ 个前驱、再各加宽 $10$ 个标号的公共整数区间 $q_0\le q\le q_1$，长 $O(R)$。所有这些标号都按 §2 预留切向缓冲。令
$$
  p=10 A/D,\quad
  G_j(q)=p\sum_{i=q_0}^q \beta(i)^2+\beta(q)^2(4A+Q_j(q)),\qquad
  W_j(q)=\max_{q_0\le i\le q}G_j(i).
                                                                    \tag{6}
$$
$\beta=0$ 时略去相乘项。$0\le W\le C'\rho A=:A_1$。

对向左上斜步，干净处由分离有
$$
           Q_{j+1}(q)-Q_j(q)\ge-C'(s_j+s_{j+1})^2 .               \tag{7}
$$
事实上 $\sqrt3\,\Delta V-\Delta U\ge-|\Delta(U,V)|^2$；若左边为负，则 $|\Delta V|\le C'|\Delta U|$，用 $A=o(1)$ 吸收二次项即得。因此 (7) 对 $G$ 和 $W$ 一样成立，包括 $\beta=0$ 的格位。从左到右 $W$ 非减，故在向右上的 $q\to q+1$ 步也成立。给 $W_j$ 各加一个只依赖排的常数，首排加零，行间递增量为 (7) 右边的绝对值，所得表记 $\widehat W$。由 (5)，它仍有 $C'A_1$ 上界，且对两种向上斜步精确非减。其排内差不变。

在干净的向右水平接触上，令 $d_e=(a_e,b_e)$，$\omega_e=W_j(q)-W_j(q-1)$。有
$$
    0\le\omega_e\le
       [\beta(q)^2(\Delta Q+p)+C'A\beta(q)(\Delta\beta)_+]_+,\qquad
                   \Delta Q=b_e+(1-a_e)/s .
$$
由于 $|b_e|\le 2A$、$1-a_e=b_e^2/(1+a_e)$，$\Delta Q$ 与 $b_e$ 同号，比例在 $[1/2,2]$。第一式用 $W_j(q-1)\ge G_j(q-1)$，以及 $4A+Q>0$ 和 $(\Delta(\beta^2))_+\le2\beta(q)(\Delta\beta)_+$。当 $b_e<0$ 且 $\omega_e>0$，它还给 $\beta(q)|b_e|\le C'(p+A|\Delta\beta|)$。因而对两种符号都有
$$
       b_e\omega_e \ \ge\ c_1\omega_e^2
                -C'(p^2+A^2|\Delta\beta|^2).                      \tag{8}
$$
对 $b_e\ge0$ 直接用 $\omega_e\le2b_e+p+C'A|\Delta\beta|$，对负号还要用 $\omega_e\le C'\beta(q)(p+A|\Delta\beta|)$。这里斜率也乘以 $\beta^2$ 很重要，否则在压到零的斜线上只得到 $O(Ap)$。

对 (2) 中每条边，$\omega_e\ge\mathcal R_j(q)$。确实，超过 $D$ 列的先前值不能达到最大，因为
$$
 \sum_{\mathrm{连续}\ D\ \mathrm{列}}\beta^2
     \ge D-C'B w\ge .9D,\quad
        B w/D=O(m^{1/4+1/200+1/3+1/12-3/4})=o(1).
$$
$4A+Q$ 介于 $3A$ 和 $5A$，且前一列与本列均干净。对不超过 $D$ 的前驱，分两类。若 $\beta=0$ 只剩不大的斜率项。若 $\beta>0$，压低正项只会扩大和本列的差。这就给出所需不等式。

### 在例外位置赋测试值

每个实点由实际 $y$ 取最近的格排，由 $x+y/s-x_0-y_0/s$ 取最近整数 $q$，平局固定向下取。干净点恢复原标号。其余点只使用 $\widehat W_j(q)$ 作测试，**不补格**。对碰例外盘的边，由投影加宽二十，两个标号及其间的固定邻域内均有 $\beta=0$。其中每个给定排上 $G,W,\widehat W$ 都不随列改变。两排号之差至多二，实际从低到高时取整后的排号非减，所以对每条这种边也有 $d_{e,y}\Delta\widehat W\ge0$。遇盘的定义包括定宽缓冲，投影在最后一次加缓冲后再加宽二十。只要求远离盘的实际边必为两干净相邻标号，跨界的边可全部按遇盘处理。

## 4. 局部平衡与过渡斜条

取 $0\le\psi\le1$ 为 (1) 上等于一的光滑截断（含固定物理缓冲），支撑在稍大工作区内，一、二阶物理导数分别为 $O(1/R),O(1/R^2)$。记 $\chi=\psi^2$，$V$ 在有标号处如前，其他实点取零。用实际坐标的向量场
$$
                    (-\chi_x V\widehat W,\ \chi\widehat W)
$$
测试平衡。因 $A=o(1)$，体力项至多 $C'A_1 Z$，无墙项。内部接触的总功等于负体力功。

* 遇盘接触有 $\sum l d_x^2\le C' B Y,\ \sum l d_y^2\le C'B Z$，用各盘两投影、§2 的截力界及沿截线积分，必要时将盘扩大固定倍。对法向第一绝对矩改用逐边截力和 $O(B^2)$ 个位置，得 $\sum l|d_y|\le C' B^2 Z$。切向第一绝对矩用 $|d_x|\le d_x^2+d_y^2$ 计。由此及刚证明的非负主项，亏损至多
$$
                 C'(A_1 B^2 Z/R+A A_1 B(Y+Z)/R).
$$
* 干净斜接触的荷载总和至多 $C' R Z$，因为 $|d_y|\ge1/2$ 且在同一法向范围。用主项非负，其余费用至多 $C'A_1 Z$。
* 对干净水平接触，横线表示两端平均。该边功除以荷载等于
$$
 \begin{aligned}
 b_e\Delta(\chi\widehat W)-a_e\Delta(\chi_x V\widehat W)
    ={}&\overline\chi b_e\omega_e-
                 a_e\overline{\chi_x}\overline V\omega_e\\
      &+\overline{\widehat W} b_e
                    (\Delta\chi-a_e\overline{\chi_x})
                  -a_e\overline{V\widehat W}\Delta\chi_x .
 \end{aligned}
$$
这里水平步有 $\Delta V=b_e$。由 $|\overline{\chi_x}|\le C'\sqrt{\overline\chi}/R$，第二项的负部用 (8) 的一半正平方和 $C'A^2/R^2$ 吸收。第三项和末项的绝对值和至多
$$
                  C'A_1 b_e^2/R+C' A A_1/R^2
$$
因为 $\Delta\chi-a_e\overline{\chi_x}=O(|b_e|/R+1/R^2)$。总水平荷载至多 $C' R Y$，而所有实际步的 $\sum l b_e^2\le C'R Z$，分别沿两轴截线积分。此处不能把整个竖向截断误差直接用 Cauchy 吸收，因为 (8) 不控制任意水平步的 $b_e^2$。

还须给 (8) 的 $|\Delta\beta|^2$ 计费。过渡斜条内及定宽缓冲里的干净水平接触荷载和至多
$$
                         C'(B w\,Y+ R Z).                         \tag{9}
$$
取 $D_*$ 为这些条的斜坐标投影的并集，宽度再加四，有 $|D_*|\le C'B w$。取 $P$ 为 $\mathbf1_{D_*}$ 的原函数，从零增至至多 $C'B w$。在略大矩形用 $P(x+y/s-x_0-y_0/s)$ 测试切向平衡。矩形四边可用固定比例缓冲选到穿过的总荷载至多 $C'Y$。事实上局部任一方向坐标流量均有 $C'Y$ 界，故在宽 $O(R)$ 的区域实际荷载总和至多 $C' RY$，对各截线平均即可。体力和端口费用至多 $C' B w\,Y$，体力用 $F\le Y$。在 $|d_y|\le1/2$ 的近横边上 $d_x\Delta P\ge0$，所需的干净水平接触上还有固定正下界。其余边荷载至多 $C' R Z$，这一项允许任意符号。得到 (9)。

## 5. 合并

由测试及 (8)–(9)，在 (1) 的核心中
$$
 \sum l_e\mathcal R_j(q)^2\le C'\left[
       A_1 Z(1+B^2/R)+\frac{A A_1 (1+B)}R(Y+Z)
       + A^2\frac{\rho^2}R Y
       +\frac{A^2}{w^2}(B w Y+R Z)\right].                       \tag{10}
$$
$p^2$ 用所有水平力和，最后一项只用过渡斜条。代入 (1)、(4) 并使用
$$
 \begin{gathered}
 A Z\le C'\big(M/m+L m^{-7/4}Y\big),\qquad
      A^2\le C'/m,\qquad R\ge m^{3/4},\\
 B\le C' m^{1/4+1/200},\quad B^2/R=o(1),\quad
 B/w=O(m^{-1/16}),\quad A R/w^2=O(m^{1/4-2/3}),\quad
                  A_1\le C'\rho A ,
 \end{gathered}
$$
即得 (3)。$\square$

**与首单位损失的关系。** 在 [FirstUnit 定理 2](FirstUnit.md) 的无跳选择中，取 $0<\eta<1/18$，$0<\tau<1/18-\eta$ 固定，$\rho=m^\tau$。对其中除去的点数以外的每个点数，在首个固定单位中除去 $o(1)$ 的损失部分，针对所有正则最优者及其所有真实平衡，(3) 左边为 $o(gY)$。这个结论在四个切点及 (1) 的各半径上一致；若同一切点只用一套固定倍率的几何级数半径，也可把这些上界相加，因有固定幂次节省。仍须研究被更早极值遮住的步、删去的斜条及小于上述半径的集中。

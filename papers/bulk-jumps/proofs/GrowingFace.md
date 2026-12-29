# 亏损增长时的孔尖截力

[FacePressure](FacePressure.md) 在有界亏损下选择两个无例外的小侧块。本篇允许例外块数增加，也保留体力和起始截线项。用到两种求和。在同一高度层上，只对一条共同截线作横向求和。在水平荷载项上，则对所有工作矩形一起作有界重叠求和。

## 1. 有限截线定理

取 [IntegerPaths](IntegerPaths.md) 的非负平衡，不加力偶。设 $\ell=m-\sigma$，$\sigma\asymp m^{-2}$。下列记号中，距离用单位正方形坐标，**位移和格块边长**仍用放大 $\ell$ 倍后的物理长度。
$$
 s=\sqrt3,\quad \xi=x-1/2,\quad w=(y-1/2)/s,\quad
 F=\sum|f_i|,\quad X=B_x+F,\quad Y=B_y+F,\quad P_*=X/m^2 .
$$
按 [VerticalCone (4)](VerticalCone.md) 记截线正测度 $\lambda_m(w)$ 和张量 $\Sigma_m$。所有横截线避开站点，$\lambda_m(w)$ 总量至多 $Y$。上尖高度记为 $D$，也允许任意内部高度。取
$$
          0<h\le a/100,\qquad
          U=\{|\xi|\le 12a,\ |w-D|\le 4h\}\Subset Q .
$$
在侧区 $6a\le|\xi|\le11a,\ |w-D|\le 7h/2$，除去物理半径至少一、半径和至多 $B$ 的圆盘后，要求有完整格标号和实际位移界 $A$，包括定宽邻域，见 [LocalEnvelope §1](LocalEnvelope.md)。可以先将原例外圆盘加宽固定物理距离，再计 $B$。取
$$
         A\ge1/m,\quad B\ge1,\qquad
         \Lambda=\max\{1/h,\ B/a,\ m A\}\le m^{2/5}.
$$
侧区之间无任何匹配要求。设
$$
  I=\frac2h\int_{D-5h/2}^{D-2h}\lambda_m(w)\{|\xi|\le 12a\}\,dw,\qquad
  F_U=\sum_{x_i\in U}|f_i|,\qquad
  Z_+=\sup_{|w-D|\le h}\lambda_m(w)\{|\xi|\le4a\}.
$$

**定理 1**　对充分大的 $m$ 有
$$
             \boxed{Z_+\le C(I+F_U+m A\Lambda P_*).}             \tag{1}
$$
常数仅依赖压缩量的比较常数。可以反射使用。几何输入只需上面列出的有限条件。因此 $a,h$ 可以变化，代价显式含 $\Lambda$。给定上界 $M=m^2\max|f_i|$，分离给 $F_U\le C M a h$。这一步不对 $I$ 作推断。

## 2. 嵌套区域

把例外圆盘的横投影并成闭集 $G$（单位坐标，空集时到它的距离为无穷）。取 $\omega=a/(100 B)$，令
$$
 Q_0(\xi)=\left|\int_0^\xi{\bf1}_{\{\operatorname{dist}(z,G)>\omega\}}\,dz\right|,
 \qquad D_0(\xi,w)=Q_0(\xi)+2(w-D+3h).
$$
至多有 $B$ 个圆盘，故 $0\le|\xi|-Q_0(\xi)\le 2B/\ell+2B\omega<a/20$。对 $0\le u\le1$ 写
$$
 \begin{split}
 T(u)&=\{D-(2+u/2)h\le w\le D+(1+u)h,\
                                      D_0(\xi,w)\le(8+u)a\},\\
 C(u)&=T(u)\cap\{|\xi|\ge(7-u/2)a,\
                              \operatorname{dist}(\xi,G)\ge(1-u/2)\omega\}.
 \end{split}
$$
令 $Z(u)$ 为 $T(u)$ 在各横截线上的最大竖力（上确界），$J(u)$ 为 $C(u)$ 内水平格接触的绝对混合分量积分，即逐边对相交部分积分 $l_e|d_{e,x}d_{e,y}|\,d\mathcal H^1$ 后相加。此处弧长为单位方形的长度。记 $j(u)=J(u)/a$。有 $Z_+\le Z(0)$。

设 $u<u'$，$\Delta=u'-u\ge m^{-1/2}$。在 $T(u')$ 的下界和 $T(u)$ 的下界之间选择一条起始横线，其在 $|\xi|\le12a$ 的竖力至多 $2I/\Delta$。该选择由两下界相差 $h\Delta/2$ 得到。用 $\phi=\psi(D_0)$ 从起始线测到 $T(u)$ 中任意高度，$\psi$ 从 $(8+u)a$ 起由一降至零，过渡宽 $a\Delta/2$。在 $Q_0$ 水平导数为零的部分，$\partial_y\phi\le0$ 即可。在其余过渡部分，
$$
    8a-10h\le|\xi|\le 9a+a/20,\qquad
            \operatorname{dist}(\xi,G)\ge\omega .
$$
故落在 $C(u')$ 内。斜边满足 $|d_x/d_y|<2/s$，应力项非正。水平格边只需保留绝对混合项。用 VerticalCone (4) 得
$$
           Z(u)\le 2I/\Delta+F_U+C j(u')/\Delta .                 \tag{2}
$$
折线处按逐边切向导数积分。若一条边平行并包含在折线上，用限制到此边的导数即可。下截线的选择随 $u,u'$ 变化，故未将一条截线的最小值用于整个起始薄带。

## 3. 工作块及共同底线

取 $r=c\Delta m/\Lambda$，$c$ 为充分小的绝对常数。于是 $r\ge c m^{1/10}$，$rA\le c$。在 $(\xi,y)$ 中按边长 $r/(5\ell)$ 的方格划分，只取碰到 $C(u)$ 的格子。用 [LocalEnvelope](LocalEnvelope.md) 的核心覆盖各格子，宽度参数为 $r$。可以居中选横向核心的起点，纵向取所需全部排及再加各两排。因 $r\to\infty$，这些排的号差至多 $2r$，与格子相交的整条水平格边都被计入。工作块及定厚缓冲包含在格心的 $20r/\ell$ 邻域中。

以下再把工作块扩大，均在格心的 $200r/\ell$ 邻域内。所有这些邻域均包含在 $C(u')$ 中。事实上 $T$ 的高度余量至少 $h\Delta/2$，$D_0$ 的余量为 $a\Delta$，内侧横界余量为 $a\Delta/2$，到例外集的距离余量为 $\omega\Delta/2$。用 $1/\Lambda\le h,\ a/B$ 和 $D_0$ 的绝对 Lipschitz 界，先选 $c$ 便够。所有放大块有绝对有界的重叠次数，且保持在清洁的侧区。

对第 $i$ 块记 $Y_i$ 为以下两项之和。

* 在工作块及定厚缓冲的高度范围内，对其加缓冲的横区间取最大截线竖力。
* 工作块及同一缓冲中全部体力的模之和。

有
$$
         \sum_iY_i\le C\frac{mh}r Z(u')
                        +C F_U+C\frac m r J(u').                 \tag{3}
$$
为证此式，对同一个水平格层，在格心高度向下 $[30r,31r]$ 个物理单位选择一条共同底线，避开所有站点。对欲估计的高度 $y_*$，以格心横坐标 $\xi_i$ 为基准，取一维截断作用在
$$
                          |\xi-\xi_i|+2(y-y_*)/s .
$$
截断在 $20r/\ell$ 以内为一，$22r/\ell$ 以外为零，非增且斜率至多 $C m/r$。从底线测到 $y_*$，接触均在扩大块内，斜边项非正。这样 $Y_i$ 至多为共同底线在 $|\xi-\xi_i|\le 100r/\ell$ 上的竖力，加扩大块的体力模之和的两倍及扩大块内的水平绝对混合项乘 $C m/r$。右端不依赖 $y_*$。同层底线的区间有界重叠，均在该底线的 $T(u')$ 截面内。格层数至多 $Cmh/r$。在体力和混合项上直接使用二维有界重叠，不再乘层数。得 (3)。

## 4. 水平混合项

记 $L_i$ 为工作块及缓冲中的水平格接触荷载之和。在每个核心中有
$$
           \sum_{\rm hor}l_e d_{e,y}^2
                     \le C A Y_i+C(A^2/r^2)L_i .                 \tag{4}
$$
核对 [LocalEnvelope §§2–4](LocalEnvelope.md) 的局部用法。以整个工作横区间上各步接触的排为标记排。该文的横移均值总变差界只需 $rA\le1$ 及格近邻的分离条件。对标记排延拓高度所得的 $W$ 满足 $|W|\le CA$，向上斜步不减，标记排横步 $\Delta W=d_y$，全部横步的 $|\Delta W|$ 之和为 $O(rA)$。用 $\chi^2W$ 测试时，上下切口的竖力、每一排间的斜力以及从缺接触到同排某边的横向平衡都在工作块和定宽缓冲内取。每一排间的斜步穿过同一条实际横截线，故相应的 $Y$ 均可以换成 $Y_i$。标记排上 Young 不等式的余量为每条横边 $C(A/r)^2l_e$，先不放大 $L_i$。其余排的横接触荷载逐条至多 $C Y_i$，它们在测试中的费用至多 $C r A^2Y_i$。在核心平方功一侧，用 [BoundarySquares (1)](BoundarySquares.md) 得到它们的平方功也至多为 $C r A^2Y_i$。以上给出 (4)。

所有横边都在 $|\xi|\le 11a$ 内，每条计有界次。在一条实际竖截线上，总水平分力至多为 $X$，格横边 $|d_{e,x}|\ge 1/2$。沿横坐标积分得
$$
                        \sum_iL_i\le C ma X .                     \tag{5}
$$
对计入 $J(u)$ 的边一次使用 Cauchy，先以整边放大，用单位坐标中每边弧长 $1/\ell$。因此
$$
 \begin{aligned}
 j(u)^2
 &\le C\frac{X}{ma}\left(A\sum_iY_i+\frac{A^2}{r^2}\sum_iL_i\right)\\
 &\le C\frac{AX}{r}\left(\frac ha Z(u')+
                     \frac r{ma}F_U+j(u')\right)
                           +C\left(\frac{AX}{r}\right)^2 .
 \end{aligned}                                                    \tag{6}
$$
最后用 (3)、(5)。注意第二行中的 $J(u')/a=j(u')$，没有留下 $a/h$ 或块的总数。由 $h\le a$ 和 $r\le ma$，置 $W_*=m A\Lambda P_*$，即有
$$
 j(u)\le C\sqrt{(W_*/\Delta)(Z(u')+j(u')+F_U)}
                                       +C W_*/\Delta .             \tag{7}
$$

## 5. 收口

令 $S=Z+j$。当 $\Delta\ge2m^{-1/2}$，在 $u$ 与中点之间用 (2)，在中点与 $u'$ 之间用 (7)。$j$ 单调不减。用 Young 不等式，对于任意固定 $0<\theta<1$ 得
$$
       S(u)\le \theta S(u')+
            C_\theta\left(I/\Delta+F_U+W_*/\Delta^3\right).        \tag{8}
$$
取 $u_i=1-2^{-i}$，$\theta=2^{-16}$，迭代到下一差第一次小于 $2m^{-1/2}$ 时停止。右边非递归项的几何和至多 $C(I+F_U+W_*)$。末项至多 $C m^{-8}(Y+X)$，因 (5) 直接给 $j\le C X$。用 [IntegerPaths (2)](IntegerPaths.md) 交换两轴，$Y\le C m^3X$，故末项也至多 $C W_*$。得到 (1)。$\square$

这一估计对有体力的起始截面仍收取 $I$。令 $a\to0$ 时，(1) 的几何条件也要重新核对，尤其是在距孔约为 $a^2$ 的侧区给出 $A,B$。

## 6. 固定正孔的应用

取 [VerticalCone §1](VerticalCone.md) 的网格、极限正孔、晶向与**全局最优者**，包括闭值和右迹，$d\le\ell^{\epsilon_*}$。本节不归一化，$\epsilon_*<1/40$。取 $a>0$ 充分小，$12a<R-D$。取 $h=4\rho$，$\rho>0$ 充分小，满足第 1 节条件，且两尖侧区距孔有固定正间隔。这由极点附近的正曲率及对称性得到。两尖的起始带
$$
       |\xi|\le12a,\qquad D-5h/2\le|w|\le D-2h
$$
均在 $|w|<D,\ |\xi|+|w|<R$ 的内部。记 $I_+,I_-$ 为上下两次使用定理 1 的平均值，$U_+,U_-$ 为相应矩形。置
$$
  Q_*=I_++I_-+F_{U_+}+F_{U_-},\qquad
  L=\log(2m),\quad l=\log(2L),\quad H_*=m^{-4/7}(dL)^{1/7},
  \quad W=\sqrt{dL/m},\quad V=(\sqrt d+L)H_* .
$$

**推论 2**　对任意 $\eta>0$，有
$$
 \boxed{\begin{aligned}
 Z(a,\rho)&\le C Q_*+C_{a,\rho,\eta} d^2 m^\eta P_*,\\
 \sigma B_x&\le C_{a,\rho,\eta}\,d^3 m^{\eta-1}(Y+M)
                +C V M+C W\big(\sqrt l\, Q_*+\sqrt{Y Q_*}\big).
 \end{aligned}}                                                   \tag{9}
$$
$Z(a,\rho)$ 为 [PortPressure (1)](PortPressure.md) 中的量。特别地，对每个非负自应力有
$$
                 \boxed{\quad B_x\le C_\eta m^{1+\eta}d^3 B_y .\quad}      \tag{10}
$$
在固定小正面积紧区间上可取统一常数。对有界 $d$，自应力仍以 [FacePressure (1)](FacePressure.md) 的对数界更强。

**证明。** 可设 $0<\eta<1/40$。由 [ThinDisks (1)](ThinDisks.md) 与 [SlitHierarchy 引理 2](SlitHierarchy.md)，在稍大侧区可取 $A=C_{a,\rho,\eta} d/m$，$B=C_{a,\rho,\eta} d m^{\eta/2}$。这里 $g\asymp1/m$，用第零层的 $H_0$。因此对固定 $a,\rho$，有 $\Lambda\le C_{a,\rho,\eta} d m^{\eta/2}$。定理 1 给 (9) 第一行，其中指数可以用 $\eta/2$。

取 $T_0=\sigma B_x$，$P_*\le C(T_0+F/m^2)$。在 PortPressure (1) 中使用 $\eta/2$，代入所证截力界。写 $D_1=C_{a,\rho,\eta}d^2 m^{\eta/2}$。在此范围内
$$
             V=o(W),\qquad D_1 W\sqrt l=o(1).
$$
于是线性项中含 $T_0$ 的部分可吸收。平方根项用
$$
        C W\sqrt{Y D_1(T_0+F/m^2)}
              \le (T_0+F/m^2)/4+C' D_1 W^2Y .
$$
$D_1 W^2\le C_{a,\rho,\eta}d^3m^{\eta-1}$。其余项即为 (9) 第二行。

自应力时 $F=M=0$。按 [FacePressure §2](FacePressure.md) 画正荷载图。其中心面的闭极限含有 $|w|\le D,\ |\xi|+|w|\le R$。该节用的 [GrowingStress §4](../../paths/GrowingStress.md) 原已允许这里的增长亏损，正荷载图的凸性也不要求 $d$ 有界。具体说，孔内排除用 [EdgeDecay (4)](../../paths/EdgeDecay.md)，支撑线收敛及孔外异向接触覆盖用 GrowingStress §§2、4。在孔边公共弧上，两侧相继的正荷载接触均长一，保留共线细分不会影响抽出的双向切链，仍与该文 §3 的无荷载排除相矛盾。故两条起始带最终全部在面内，$I_+=I_-=0$。代回 (9) 即得 (10)。固定紧参数带的一致性由取反例子列、固定极限孔和上述 $a,\rho$ 得到。$\square$

在得分梯度平衡中，即使 $f_i$ 很小，也可能每个点均有体力。正荷载图未必围出以上凸面，不能在 (9) 中删掉 $Q_*$。此外 $VM$ 项的尺度本身也不足以直接应用 [WindowSum 定理 2](WindowSum.md)。

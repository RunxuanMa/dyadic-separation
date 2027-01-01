# 绕孔的两族斜步压力

> 暂停时保存的推导草稿，尚待独立审查。文中结论暂不作为已证输入。

目的在于把外侧完整排的横步系数改成零。先在连续变量中构造压力，再给有限参考格的星逐点赋值。下文的压力是**测试速度用的辅助系数**。不要求它只作用在接触上，亦不把它解释成真实最优点集的自应力。

## 1. 参考坐标与结论

用 [FastLong](../proofs/FastLong.md) 的两种孔带，各自独立使用。记 $s=\sqrt3$。按参考标号取
$$
      x=i/(2m)-1/2,\qquad w=(j-k/2)/(2m),\qquad T_m=k/(4m).
$$
于是 $-1/2\le x\le 1/2,\ |w|\le T_m$，水平步长 $1/m$，向上斜步为 $(\pm1,1)/(2m)$，相应物理方向 $d_\pm=(\pm1/2,s/2)$。置
$$
 a=\alpha n/\ell^2,\quad H(x,w)=V_a(x+1/2,s w+1/2)-\tau_a,\qquad
          h_0=\tfrac23 H\theta(H),
$$
$\theta$ 用 [ShortExterior §2](../proofs/ShortExterior.md) 的截断。$V_a$ 是单位箱连续极值测度的势。沿用该文 $a_i=u(X_i)/\ell$ 及 $F_i$。在匹配的区域，
$$
              H(x_i,w_i)=a_i+o(1),\qquad
          (H_x,H_w/s)(x_i,w_i)=F_i+o(1) .                         \tag{1}
$$
此处 $(x_i,w_i)$ 指参考位置。由 [AdaptiveBand 引理 1](../proofs/AdaptiveBand.md) 及证明即可，$d=O(1)$，中心和尺度的微小差异一致趋零。$H$ 的梯度有统一 Lipschitz 界，因为密度有界，距离核的二阶导数模由 $C/|z|$ 控制，对有界区域积分一致有界。

选固定正整数 $p$ 及常数 $A,d_0$，满足
$$
      R_{\rm sup}<A=\frac1{4p}<d_0<.03 .                          \tag{2}
$$
$R_{\rm sup}$ 是所选紧带的连续孔上 $|x|+|w|$ 的上界，可稍放大覆盖 $a$ 随 $E$ 的变化。第一深窗可先缩小固定孔带，第七宽度如 [SeventhForce §1](../proofs/SeventhForce.md)，可用 $p=84$，$1/336>R_7+10^{-10}$。在 (2) 之后固定充分小的 $\gamma>0$。

**定理 1。** 存在三个有界非负系数 $l_+,l_-,h$。以
$$
               \partial_\pm=\partial_w\pm\partial_x,\quad
                    \psi(t)=\theta(t)+t\theta'(t)
$$
记方向导数。它们有如下性质。

1. $l_\pm$ 的 Lipschitz 范数一致有界，$\partial_\pm l_\pm$ 分别连续且等度连续，允许用域内的单侧值。$h$ 在固定 $w$ 上一致 Lipschitz，$h_x$ 一致等度连续，允许给 $h$ 加只依赖 $w$ 的阶梯项。满足
$$
    \tfrac12\big(d_+\partial_+l_+ +d_-\partial_-l_-\big)
                   + e_x h_x=\psi(H)(H_x,H_w/s).                   \tag{3}
$$
在四墙上 $l_+=l_-$。
2. 在 $H$ 足够小的固定邻域，三者都等于 $h_0$，包括整个孔。全域 $l_\pm\ge h_0/2$。$|w|\le d_0$ 上 $h\ge h_0/2$。但在
$$
                        |w|>d_0,\qquad h=0 .                     \tag{4}
$$
3. 所有固定界允许依赖 (2)、孔带和 $\gamma$。这里的 $d_0$ 不随网格变化，不能据此直接取到 $D$ 或 $R$。

## 2. 改动不改变体力的公式

初始取三系数都等于 $h_0$，直接计算得 (3)。对标量函数 $\Phi$，作 Airy 应力函数的如下坐标变换
$$
       \delta l_\pm=2(\Phi_{xx}\mp\Phi_{xw}),\qquad
                         \delta h=\Phi_{ww}-\Phi_{xx}.            \tag{5}
$$
则 $\partial_\pm\delta l_\pm=\mp2\partial_x\delta h$，故 (3) 的左端不变。只依赖 $w$ 的有界函数也可直接加在 $h$ 上。条件 $\Phi_{xw}=0$ 于各墙保证两斜系数在墙上相等。

先构造一个非负的齐次改动，使 (4) 的水平支撑约束与 $\delta l_\pm$ 在外带都有严格正下界相容。再作允许符号的改动去掉原来的 $h_0$，以前者的大倍数覆盖后一项可能出现的负号。

## 3. 平移相差半周期的两个函数

选 $R_{\rm sup}<r<b<A$，使 $c=2A-b<d_0$。取 $0\le f\le2$ 光滑、偶、周期 $4A$，满足
$$
         f=0\quad (|x|\le r),\qquad f(x+2A)=2-f(x).
$$
例如用 $1-\vartheta(\cos(\pi x/(2A)))$，其中 $\vartheta$ 是光滑奇函数、值在 $[-1,1]$，当自变量不小于 $\cos(\pi r/(2A))>0$ 时取一。由 (2)，$f$ 关于 $x=\pm1/2$ 对称。取 $F''=f$，$F(0)=F'(0)=0$。

令 $\phi$ 为光滑奇函数，$0\le\phi'\le1$，在 $|w|\le b$ 为 $w$，在 $w\ge c$ 为 $A$。例如在 $[b,c]$ 使导数从一降到零，关于中点的两个对称值相加为一。取
$$
                \Phi^0(x,w)=\tfrac12(F(x+\phi(w))+F(x-\phi(w))).
$$
写 $f_\pm=f(x\pm\phi)$，则
$$
 \begin{aligned}
       \delta l_+^0&=(1-\phi')f_+ +(1+\phi')f_-,\\
       \delta l_-^0&=(1+\phi')f_+ +(1-\phi')f_-,\\
       \delta h^0&=(\phi'^2-1)(f_++f_-)/2+
                       \phi''(F'(x+\phi)-F'(x-\phi))/2 .
 \end{aligned}                                                     \tag{6}
$$
两斜项非负且在 $|w|\ge c$ 同为二。在竖墙上用 $f$ 的反射，水平墙用 $\phi'=0$，有 $\Phi^0_{xw}=0$。在 $|w|\le b$ 水平项为零，两斜项同时在 $|x|+|w|\le r$ 消失，这使压力能绕过整片孔而不必在那里匹配三角格。$|w|\ge c$ 时水平项为负一。给 $\delta h^0$ 在 $b<|w|\le d_0$ 加足够大的常数，在 $|w|>d_0$ 加一，其他不变，得到 $\widetilde h^0$。此项全域非负，$b<|w|\le d_0$ 时至少一，$|w|>d_0$ 时为零。

## 4. 在两外带消去水平压力

固定 $c<c_1<c_2<d_0$。只在 $|w|\ge c_1$ 作下述构造，那里 $H>2\gamma$ 有余量。先在上带令 $t=T_m-w$，把 $h_0(x,w)$ 关于两竖墙作偶反射延拓，记为 $\bar h_0$。取
$$
       U(x,t)=-\frac12\int_0^t
             \int_{x-(t-z)}^{x+(t-z)}\bar h_0(y,T_m-z)\,dy\,dz .
$$
它满足 $U_{tt}-U_{xx}=-h_0(x,T_m-t)$，$U=U_t=0$ 于 $t=0$，且 $U_x=0$ 于竖墙。下带以反射作同样构造。以 $\zeta(w)$ 光滑截断，$|w|\le c_1$ 为零、$|w|\ge c_2$ 为一，置 $\Phi^1=\zeta U$，内侧延拓为零。由 (5) 有
$$
           \delta h^1=-\zeta h_0+2\zeta' U_w+\zeta'' U,\qquad
                 \delta h^1=-h_0\quad (|w|\ge c_2).
$$
这里以 $U_w$ 表示复合后的导数。$\Phi^1_{xw}$ 在各墙为零。

核对正则性。偶反射后的 $\partial_x\bar h_0$ 可在镜面跳跃。但 $U_{xx},U_{xt}$ 分别为
$$
    -\tfrac12\int_0^t\left(\partial_x\bar h_0(x+t-z,T_m-z)
                     \mp\partial_x\bar h_0(x-t+z,T_m-z)\right)\,dz .
$$
积分中的两条线均以单位速度过镜面。参数改动 $\epsilon$ 时，跨镜面部分的长度为 $O(\epsilon)$，其余部分用有界 Lipschitz 常数。故两式连续且有统一 Lipschitz 界，$U_{tt}$ 亦然。对 (5) 的方向导数公式可先按分布验证。此时右端 $\partial_x\delta h^1$ 在原闭方形上从内部连续延拓且等度连续，故沿相应直线积分成立。由连续性，包括端点在墙上的格步。这里没有对镜像延拓作跨墙的一致一阶展开。

最后令
$$
          l_\pm=h_0+\delta l_\pm^1+C_*\delta l_\pm^0,\qquad
          h=h_0+\delta h^1+C_*\widetilde h^0 .
$$
$\delta l_\pm^1,\delta h^1$ 可能非零的范围内 $\delta l_\pm^0=2$，在该范围和 $|w|\le d_0$ 的交集上还满足 $\widetilde h^0\ge1$。取固定充分大的 $C_*$ 即证全部断言。$\square$

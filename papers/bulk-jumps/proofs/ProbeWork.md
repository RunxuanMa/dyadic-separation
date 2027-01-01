# 一份正则损失须由水平速度越界或阻挡间隙打开来支付

[ProbeFlow](ProbeFlow.md) 中体力的竖分量沿所选步长的阻挡图传递。对正则运动，把每一路的费用拆开。即使上墙力任意大，若全部水平速度都在两竖墙速度之间，且阻挡图上的非接触间隙不增加，那么能承担的归一连续下降至多是能量窗宽的常数倍。下面给出带余量的版本。允许换支和任意多的连续下折。

## 1. 固定点数的公式

用 [InversePressure §1](InversePressure.md) 的物理坐标，边长 $\ell=m-Eg^2/2$，最小间距一，$S$ 为物理距离和。为区别首段长度 $z$，以 $y=-S/(mn)$ 表示物理得分变量，点表示对 $y$ 求导。在正则段取任一真实全局最优支，写
$$
   s=\frac{dE}{dy}>0,\qquad
   \lambda=\frac{ng^2}{2m},\qquad
   u_i=-2\dot x_i/g^2,\quad v_i=\dot y_i,\quad
   r_i=\operatorname{dist}(u_i,[0,s]).
$$
其中 $y_i$ 为物理竖坐标，$v_D=0,\ v_T=-g^2s/2$。两竖墙的 $u$ 读数为 $0,s$。记 $f_i=\nabla_i S/n^2$。取任何 $0\le\tau\le\ell$，取 ProbeFlow (2) 中任一未扰动的路径流。每条路 $P$ 的非墙弧沿上行用 ProbeFlow (1) 中的 $a,b,L$，置
$$
        c_e=a/b,\qquad d_e=\dot L/(2b).
$$
下墙到 $i$ 的弧取 $c_e=0,\ d_e=\dot y_i$，$i$ 到上墙的弧取 $c_e=0,\ d_e=\dot\ell-\dot y_i$。在站点处写 $k_{Pi}=c_{\rm 入}-c_{\rm 出}$，缺弧的系数取零。每路定
$$
       C(P)=\tfrac12\sum_{i\in P}|k_{Pi}|,\qquad
       O(P)=\sum_{e\in P}(d_e)_+ .
$$
$k$ 不计墙点。因为墙弧系数零，$\sum k_{Pi}=0$。$C(P)$ 是余切序列在两端补零以后的总变差的一半。在同向直段内部 $\dot x$ 的取值不计费。仅非接触行及未贴墙行可对 $O(P)$ 有正贡献。记
$$
 \begin{aligned}
   \bar C &=\sum_P w_P C(P),\\
   \mathcal R &=\lambda\sum_i
            \left(|f_{ix}|+\sum_{P\ni i}w_P|k_{Pi}|\right)r_i,\\
   \mathcal O&=\frac nm\sum_P w_P O(P).
 \end{aligned}                                                     \tag{1}
$$

**定理 1。** 每份这样的流都满足
$$
 \begin{aligned}
   1&=\lambda\left(\sum_i f_{ix} u_i+s w_{\rm top}
                             +\sum_P w_P\sum_{i\in P} k_{Pi}u_i\right)
                      +\frac nm \sum_P w_P\sum_{e\in P}d_e ,\\
      &\boxed{\quad 1\le\lambda s(1+\bar C)+\mathcal R+\mathcal O .\quad}
 \end{aligned}                                                     \tag{2}
$$
当 $\tau>0$ 时一律有 $\bar C\le4\ell/\tau^2$。当 $\tau=0$ 时，$\mathcal O=0$，但不直接给 $\bar C$ 上界。

**证明。** 每弧的竖速度差满足
$$
               v_{\rm 末}-v_{\rm 首}
                  =d_e+(g^2/2)c_e(u_{\rm 末}-u_{\rm 首}) .
$$
墙弧的 $u$ 端值可任填。对每路求和，再按流相加，左端为 $-\sum_i f_{iy} v_i-(g^2/2)s w_{\rm top}$。代入 $1=-(n/m)\sum f_i\cdot\dot X_i$，即得等式。

将每个 $u_i$ 截在 $[0,s]$，截去的模为 $r_i$。$\sum_i f_{ix}=0$，$\sum_i|f_{ix}|\le1$，故截断后第一项至多 $s/2$。第二项至多 $s/2$，每路的截断项至多 $s C(P)$。取正部即得不等式。$\tau>0$ 时由 $C(P)\le\sum_{e\in P,\ b_e>0}|a_e|/b_e$，$|a|<1,\ b>\tau/2$，竖程不超过 $\ell$，得所述上界。$\square$

**最短链上的含义。** 在任何从左到右横坐标严格递增的实际接触路径 $P'$ 上，由端点速度可知
$$
  \max_{i\in P'}r_i\le \sum_{ij\in P'}(u_i-u_j)_+
                   =\frac{2}{g^2}\sum_{ij\in P'}(\dot x_j-\dot x_i)_+ .
                                                                    \tag{3}
$$
可对正偏差只从该点向右算，对负偏差只从左端算。特别在最短贯穿链上，令 $\kappa_e^2=2(1-x_j+x_i)/g^2$，有 $\sum_{e\in P'}\kappa_e^2=E$，(3) 右端为 $\sum_{e\in P'}(-\tfrac{d}{dy}\kappa_e^2)_+$。若各弯折只加深或仅保持原比例，链上完全不贡献 $\mathcal R$。对没有任何贯穿路径的点，仍用 (1)，不能擅自删掉。

## 2. 真实九窗的连续损失上界

取第一深窗 [NineBudget](NineBudget.md) 或第七宽度 [SeventhForce](SeventhForce.md)，各用各自选取条件。以下只需 $m\asymp\sqrt n,\ 0<c_0\le mg\le C_0$，$E$ 有界。每窗 $I=(s_0,t_0)$ 宽 $h$，$D(E)=[F_n(1/\ell(s_0)+)-F_n(1/\ell(E))]/n$，$D(t_0)>z>0$。取首段 $0<D<z$ 的正则集 $\mathcal G$，$Z=D'$。记 $H_z$ 为内跳跳过的归一得分层在 $(0,z)$ 中的长度，只计开窗内部。

给定 $L_*>0$，在正则点取
$$
     \Psi(E)=\inf\min(1,\mathcal R+\mathcal O)
                \quad\text{限于}\quad \bar C\le L_* .            \tag{4}
$$
可遍历该点所有最优支、合格轴序、步长及路径流，空集取一。也可以只在某个可测选择上取值。无附加限制的下确界半代数可测，因固定 $n$ 只有有限条简单路径，闭或开弧条件及费用均为半代数条件，最优支可先作有限解析分割。

**定理 2。** 对任意可测集 $A\subset\mathcal G$，
$$
 0\le\int_A(1-\Psi)Z\,dE\le
      h\,\lambda(1+L_*)\sup_I(m/\ell).                            \tag{5}
$$
例如 $0<\tau_*\le1$，取 $L_*=4m/\tau_*^2$，则 (4) 包含**每个** $\tau\in[\tau_*,1]$ 的所有上述流。此时对同组九窗
$$
   0\le 9z-\sum_jH_{j,z}
               -\sum_j\int_{\mathcal G_j}\Psi_j Z_j\,dE
              \le C\sum_j h_j/\tau_{*,j}^2 .                    \tag{6}
$$
$C$ 可依赖所定网格紧带。若 $h_j=O(m_j^{-\xi})$，可取 $\tau_{*,j}=m_j^{-a}$，$0\le 2a<\xi$。在所有无跳的窗口内，固定 $0<\eta<1$，除去合计 $O_\eta(n^{-(\xi-2a)/2})$ 长的相对得分层，各个剩余层**同时**要求每份所取流有 $\mathcal R+\mathcal O\ge1-\eta$。这里 $z$ 先固定，$n$ 最后充分大，各窗可用完全不同的构型和流。

**证明。** [InversePressure (3)](InversePressure.md) 给
$$
             1/s=(\ell/m)Z+\lambda F_n(1/\ell)/n^2 ,
$$
故 $sZ\le m/\ell$，由 (2) 得 (5)。对每个固定 $n$，有限解析分割、严格单调及左连续给 $\int_{\mathcal G}Z\,dE=z-H_z$，无左端跳幅，亦不含右端右跳。相加即 (6)。对于无跳窗口以得分换元，再取并集即得共同层陈述。$\square$

## 3. 反向检验

(6) 的用途是从全部连续损失中删去两类费用都小的部分。允许水平速度越界很大，也允许阻挡图在真接触以外打开，条件只看它们经 (1) 加权后的量。如果对某组能把 (6) 中积分和独立压到 $9z$ 以下并留固定正余量，就会得到这组至少一次跳。还没有这样的上界。仅用一类阻挡图把另一类间隙忽略会出错。特别是 $\tau>0$ 可能跳过极平的真接触，$\tau=0$ 又可能有 $\bar C\gg m$。

# 参数 23 的四原子真跳。少一点后仍须有相同的四峰极限

## 1. 比较对象

这里用 [FourOrbits 定理 1](../../paths/FourOrbits.md) 第一行。置
$$
 \begin{gathered}
 M+sk=(-2+3s)(2+s)^j,\quad s=\sqrt3,\quad n=(M+1)(k+1)/2,\\
 z=(16+s)/23,\quad \theta=23/(4s),\quad c_{23}=23s/128,\qquad
 L=1-z,\quad e=1-4L,\quad K=1/e,\quad r_4=4K,\quad
 \mu_4=\theta(K-1)-4K .
 \end{gathered}
$$
$t_4$ 为该文的 $a_4$，对应 $\mu_4=-11.4337\ldots$。同一轨道还有双原子真跳 $t_2$，其删点比较见 [SignedVacancy](SignedVacancy.md)。用同文的 $X,\ell,B,N=2Mk$ 和最近方心标号 $q_0$，写 $R=S(X)-C_X(q_0)$。$F^{\rm mat}$ 指 [Eleven §1](Eleven.md) 的单空位匹配类，固定容差取足够小。注意原问题是 $n$ 点，匹配类研究的是 $n-1$ 点。

**定理 1**　对任意 $N(\ell t-1)/B\to\mu_4$，
$$
    F^{\rm mat}(t)=R+c_{23}P_*r_4+o(1),\quad
    F^{\rm mat}(t+)=R+c_{23}P_*r_4+o(1).                            \tag{1}
$$
达到此常数项的匹配序列必最终使用 $q_0$。其相位极限 $\rho$ 是四个正原子，每个质量 $K$，循环间隔均至少 $L$。而且在每个空位反射相位，按 Eleven (7) 分开实际格步上的三项增量，中间的负质量也必为零。

这里没有断言 $t_4$ 的有限跳幅消失。事实上原点数的已知下界是 $1/(20k)$，小于 (1) 当前保留的精度。

## 2. 下界及空位的反射相位

写 $L'k+R'M=1$，$0<L'<M$。由 $j=1$ 的 $(M,k)=(5,4)$、$(L',R')=(4,-3)$ 用 $(2L'-3R',2R'-L')$ 更新，故两系数一奇一偶，$L'$ 与 $k$ 同奇偶，$R'$ 与 $M$ 同奇偶。对中心附近的空位设 $(u,v_0)=(2i-M,2l-k)$。四个相位为
$$
   S_q=\left\{\pm\frac{L'+R'+(u-v_0)z}4,\quad
              \pm\frac{L'-R'+(u+v_0)z}4\right\}\pmod1              \tag{2}
$$
（抽子列固定整数剩余类和偏移）。任意两点之差都不是整数倍 $L$。同对常数差为半整数，不同对若常数差为整数，则 $z$ 的系数差是奇数的一半。特别地四点互异。对最近点有
$$
     S_{q_0}=\{\pm a,\ \pm(1/2-a)\},\qquad a=L/4 .
$$

在 $\pm.115,\pm.345$ 各放 $K-L\eta$，在 $\pm(1/2-a)$ 各放 $-e\eta$，在 $1/2$ 放 $e\eta$。记总质量 $r=4K-\eta$。用长 $L$ 窗
$$
          W(t)=\rho((t-L,t]),\qquad V=1+Lr-W,\qquad
                        \mu(\rho)=\theta\int(V-1)^2-r.
$$
$\eta=0$ 时 $V$ 只取 $0,K$，故参数为 $\mu_4$。在 $V=0$ 的区间，$\partial_\eta V\ge0$，而 $\left.\partial_\eta\mu(\rho)\right|_0>.016$。用 [fifteen.py](../certificates/fifteen.py) 按相位及其 $L$ 平移分段检查。取 $\eta>0$ 足够小，整体再乘 $1-\eta^2$，得到严格水平余量与严格参数余量。用 SignedVacancy 引理 2 并令 $\eta\downarrow0$，得到 (1) 的严格下界。

## 3. 所有空位的四窗界

任一有竞争力的单空位匹配序列由 Eleven §§3–4 有 $O(B)$ 的最大物理位移，实际参数趋于 $\mu\ge\mu_4$，空位距方心有界。其证明只用固定正 $D$ 的负错配、互素及无理相位步长。符号相位测度与三项切口也沿用该文，特别地
$$
 \begin{gathered}
 \rho=df+r\,dt,\qquad V(t)=1+f(t-L)-f(t),\quad
 C=1+Lr,\qquad b=\operatorname{ess\,inf}V\in[0,1],\\
 H=\int(V-1)^2,\qquad \mu=\theta H-r,\qquad
 \limsup(S(Y)-S(X)+C_X(q))\le c_{23}(P_*r+\Delta_\Phi w),            \tag{3}\\
 \Delta_\Phi=P_*+\Phi_c,\quad w=\sum_{s_0\in S_q}(U_{s_0}-D_{s_0}).
 \end{gathered}
$$
上界允许 $w$ 有负项。普通 $L$ 窗的质量至多 $C-b$。以 $s_0\in S_q$ 为终点时，取从 $(s_0-L)^+$ 到 $s_{0,U}$ 或从 $s_{0,D}$ 到 $(s_0+L)^-$ 的两个特别窗，质量至多 $C+b$。

**引理 2**　普通 $L$ 窗以及从 $(s_0-L)^+$ 到 $s_{0,D}$ 的窗的质量都至少为 $-E$，其中 $E=(4-er)_+$。因此
$$
          w\le4(C+b+E),\quad V\le C+E,\quad H\le(1-b)(Lr+E).
                                                                    \tag{4}
$$
**证明。** 若窗内没有缺口，则质量非负。若仅一个，以长 $e$ 的子弧覆盖它。其补弧由四个 $L$ 窗组成，故质量下界为 $r-4C=er-4$。若结尾为 $s_{0,D}$，将该子弧从 $(s_0-e)^-$ 取到 $s_{0,D}$，其补弧的第一个窗用 $C+b$，余下三个都用普通左切口的 $C-b$。

若至少两个，补弧长 $1-L=3L+e$。从其起点铺 $j'$ 个 $L$ 窗，终点反向铺 $4-j'$ 个，取 $j'=1,2,3$。三种重叠区间长度均为 $L-e$，两两分离。补弧只有至多两个缺口，故可选一个重叠区间不含任何缺口。特别窗的情形允许首个窗用 $C+b$，其余三个平均仍足够，起点一侧连续采用左切口，终点一侧连续采用右切口，重叠的内部或端点都无负项。故补弧质量至多 $4C$。普通窗可先取一般位置。这样证明了质量下界，(4) 由同一起点的两个窗相减及 $\int V=1$ 得到。$\square$

若 $r\ge r_4$，则 $\mu_4\le(\theta L-1)r$，而 $\theta L<1$，所以必有 $r\le r_4$。因 $L>e$，得 $C+E\le K$。由 [CenterWeight §4](CenterWeight.md)，$\Delta_\Phi<.013$，而 $c_{23}\cdot.013\cdot4(1+K)<.21$，故 $q\ne q_0$ 所需的至少 $.25+o(1)$ 删除费用差已不能补偿。只剩 $q=q_0$。再写
$$
         \epsilon=r_4-r,\qquad E=e\epsilon,\qquad J_0=C+E.
$$
由 (1) 下界和 (3)、(4)，$.31\epsilon\le.013\cdot4(1+K)$，故 $\epsilon<2.2$，$C>11.4$，$E<.185$。

## 4. 用十五个窗控制同相位抵消

由 (3) 和 $\mu\ge\mu_4$，
$$
   0\le\int V(J_0-V)=J_0-1-H
         \le (1/\theta-L+e)\epsilon <.157\epsilon                   \tag{5}
$$
（$\epsilon=0$ 时末项取等）。于是 $b\le.016\epsilon$，因为左边至少 $b(J_0-1)$。设 $D(t)=\operatorname{dist}(W(t),C\mathbb Z)$。在 $W\ge0$ 上 $\min(V,W)\le 2VW/C$，在 $W<0$ 上 $W\ge-E$ 且该集合测度至多 $1/C$。所以
$$
                          \int D\le .035\epsilon.                 \tag{6}
$$

先估计相位 $a=L/4$ 的负质量。因 (2) 没有相位恰在两端，Eleven (7) 给出
$$
   U_a-D_a\le 2(C+b)-\rho\big((a-L,a+L)\big) .                     \tag{7}
$$
右边取普通开弧，不含端点处可能出现的正原子。令
$$
  \tau=15L-3,\qquad
      I=(1/2-L-\tau,\ -1/2+3L/2),\qquad |I|>.008 .
$$
对几乎所有 $t\in I$，子弧 $(t,t+\tau)$ 严格包含于 (7) 的弧中，删掉的两端小弧不含缺口。记 $M_t$ 为该子弧的质量。我们有
$$
             M_t\ge r-\tfrac52 C=\tfrac32 C-E .                    \tag{8}
$$
为此用以 $1/2$ 为中心的坐标。子弧的补弧包含于 $[-L,3L/2]$，多出的两端均无缺口。按关于中心的反射对称，后者的质量等于 $[-L,L]$ 的质量加两侧宽 $L/2$ 的外带质量的一半。这又是以下五个 $L$ 窗的质量和的一半：
$$
 [-L,L-L],\quad[0,L],\quad[-L/2,L/2],\quad
            [-3L/2,-L/2],\quad[L/2,3L/2].
$$
在可能有原子的端点，可将五个窗作为一个整体先向一侧平移小量，再向另一侧平移相同小量，取平均和极限。此时各端点按半质量计算，最外边界无负项。(8) 得证。

另一方面 $\sum_{j'=1}^{15}W(t+j'L)=3r+M_t$。若 $D_t=\sum_{j'=1}^{15}D(t+j'L)$，则
$$
          \operatorname{dist}(M_t-3E,C\mathbb Z)\le D_t .
$$
若最近的倍数至少为 $2C$，则 $2C-M_t\le D_t$。否则由 (8) 有 $D_t\ge C/2-4E$，故 $2C-M_t\le C/2+E\le2D_t$。与 (7) 合并即得
$$
                       U_a-D_a\le2b+2D_t .
$$

在 $1/2+a$ 处把 $I$ 平移半周，所用的反射对称变为关于零。在其余两处作反射。$D(L-t)=D(t)$ 由 $\rho$ 偶对称得到。相应的 $4\cdot15$ 个采样区间为
$$
 I+\lambda+j'L,\qquad L-(I+\lambda+j'L),\qquad
              \lambda=0,1/2,\quad 1\le j'\le15 .
$$
它们模一两两不交，[fifteen.py](../certificates/fifteen.py) 直接排序验证。因此
$$
                   w\le8b+\frac{2}{|I|}\int D\le9\epsilon .
$$
因为 $9\cdot.013<.31$，(3) 和严格构造的比较强迫 $\epsilon=0$。此时每个 $U_{s_0}-D_{s_0}\le0$，又因 $\Delta_\Phi>0$，达到 (1) 的序列必须每项取零。因而 $\rho\ge0$，$V\in\{0,K\}$ 几乎处处。$W$ 有界变差，只取 $0,K$，故其导数只有有限个 $\pm K$ 跳跃。由无理平移，$\rho$ 的无原子部分只能均匀，且各原子质量是 $K$ 的整数倍，见 [TwoAtoms §3](../../paths/TwoAtoms.md)。$W=0$ 占正测度，排除均匀部分。窗上界使每个原子等于 $K$ 且间隔至少 $L$。总质量为 $4K$。定理得证。$\square$

# 固定孔的两个深窗，外部长排横边的开隙可以全部不计

[OpeningRates (5)](OpeningRates.md) 中只要一条长排的任意未接触横边张开，就会在相应项付费。现在在离孔任何固定正余量处，所有这些项可以**同时删掉**。仍使用实际全局最优者。删掉的是导数上界中的行，不是说真实平衡在长排上没有荷载或没有弯曲功。

## 1. 结论

取 [AllClean (1)](AllClean.md) 或 [SeventhForce §3](SeventhForce.md) 各自的网格与开窗。任给固定 $0<c_0\le mg\le C_0$，使用 $u,K,r_i$ 及 $d$ 如 [AdaptiveBand](AdaptiveBand.md)，按 [SparseOpenings §1](SparseOpenings.md) 计实际间隙 $s_e$、权 $w_e$ 和固定箱投影 $L_e$。长排是参考横坐标为整数的排，**不要求这排恰好贯穿**。

**定理 1。** 有 $c>0,C,R<\infty$。任给充分小的固定 $\gamma>0$，可选 $0<z\le1$，使充分大网格上相对于窗起点损失不超过 $z$ 的任一闭值全局最优者都具有下列性质。

* 可取 [ShortExterior](ShortExterior.md) 的匹配。写 $a_i=u(X_i)/\ell$，选定 $N_*$ 如该文第 1 节。
* 有一组点对及墙标记 $\mathcal L$，点对长度至多 $R$，满足
$$
 \boxed{\begin{aligned}
        &\sum_{\mathcal L}w_e s_e\le C m d,\qquad
       W(v)+cN_*(v)\le C\sum_{\mathcal L}w_e (L_e(v))_+
                          &&\text{对所有速度 }v,\\
        &\min(a_i,a_j)\ge 3\gamma,\ ij\in\mathcal L
               \quad\Longrightarrow\quad
              ij\text{ 为参考斜边或短排横边} .
 \end{aligned}}                                                   \tag{1}
$$
墙标记仅用参考贴墙位置。在 $a\ge3\gamma$ 部分，连长度超过格邻的替代弦也不用。$c,C,R$ 与 $\gamma$ 无关。起用的 $m$ 下界可在 $z$ 之后选择。$W(v)=-\sum F_i\cdot v_i$。
* 对任意正则最优支，令 $D$ 为从左端右迹计的归一损失，$Z=D'_E$，则有
$$
       \boxed{\quad Z+N_*(X')/m
                   \le C/m+\frac C m\sum_{\mathcal L} w_e(s_e')_+ .\quad}      \tag{2}
$$

在固定孔带上 $u/\ell$ 的正下界等价于离连续孔有固定正的单位箱距离。因而可以先指定例如 $|w|\ge D_{\rm hole}+\delta$ 的两条完整带，再选小 $\gamma$ 同时去掉整带中所有长排横边，包括两竖墙旁。$D_{\rm hole}$ 为孔在 $w$ 坐标中的半高。

## 2. 接合两种压力

由 [OpeningRates §2](OpeningRates.md) 取固定余量的完整匹配和 $d=O(1)$，允许 $z$ 随 $\gamma$ 减小。经验孔与连续孔的换算用 AdaptiveBand (2)。条件在所有合格轴序上逐个使用。以下不再用任何关于真实压力或角速度的假设。

用 ShortExterior §2 的 $\theta$，并用 [CellWork](CellWork.md) 的 $\chi,\phi$。置 $u_i=u(X_i)$。给定小 $\delta>0$，按 CellWork 取例外点、锥带宽 $f$ 及有限张胞元图，但作如下局部化。

1. 只对 $\min(a_i,a_j)\le\gamma/3$ 的标记点对补图。取这些端点及第 2 节原始标记中 $a_i\le\gamma/3$ 的点并扩大 $10^4$，作 AdaptiveBand (3) 的例外集，沿用带宽引理。用该文 (4) 末式时，局部拟合的 $40h_i$ 球全在 $u/\ell<\gamma/2$ 内。事实上 $h_i=\theta_0 r_i$，小参数 $\theta_0$ 可先取得比 (2) 的距离比较常数足够小。于是 (4) 的误差可写成 $\zeta (V+A_c)$。带宽取值满足 $\max f=o(m)$。
2. 在各图用内侧压力
$$
                  p^{\rm in}(X)=\big(1-\theta(u(X)/\ell)\big)
                         \frac{f(X)}\alpha\phi(u(X)/f(X)).
$$
正支撑离墙有固定宏观余量。没有墙面项。在 $\gamma/4\le u/\ell\le 3\gamma$ 的过渡邻域，所有图都是未改动的实际图，充分大网格上没有补点或标记点。确实这里外部匹配充分，单位三角格覆盖半径为 $1/\sqrt3$，实际固定邻域仍有半径小于一的覆盖，故任意饱和补全不能再放点。内星的六个面均有正长度、其他格点距星中心至少 $\sqrt3-o(1)$，故三角片边长 $1+O_\gamma(1/m)$。这一部分也不碰角。原始标记阈值先固定，再令 $m$ 充分大。
3. 记内侧各图面权的平均为 $a_{ij}^c$。按 CellWork (5)–(6)，有
$$
 \left|\sum a_{ij}^cD_{ij}
         +\sum_i\big(\chi(u_i/f_i)-\psi(a_i)\big)F_i\cdot v_i\right|
                                  \le (\delta+o_\gamma(1))N_* .  \tag{3}
$$
为核对过渡项，$\theta$ 不恒零处 $u/f>4$，故 $\chi=1$，$f\phi(u/f)=u-O(f)$。乘积求导给
$$
 \alpha\nabla p^{\rm in}
     =(\chi(u/f)-\theta(u/\ell)-(u/\ell)\theta'(u/\ell))\nabla u
                 +O(\lambda)+o_\gamma(1)
$$
几乎处处，$\lambda$ 是 $f$ 的 Lipschitz 上界。最后一项使用 $\max f/(\gamma\ell)=o_\gamma(1)$，$O(\lambda)$ 系数不含 $1/\gamma$。有效胞元上的积分用实际面积，过渡区为 $\alpha+o_\gamma(1)$，其余区域误差同 CellWork (6)，按第 1 项说明只用 $N_*$。这里的 $\psi$ 恰为 ShortExterior (4) 中的系数。所有 $a^c>0$ 的点对都有两端 $a_i<3\gamma$，费用由 CellWork (3) 给出。

将 (3) 与 ShortExterior (4) 相加。记 $P_0$ 为两图支撑并集上的 $w_e (L_e)_+$ 之和，令
$$
 A_{c,0}=\sum_{\substack{ij\text{ 计入 }A_c\\
                       u_i\ge 5 f_i/2,\ u_j\ge 5 f_j/2}}r_{ij}|D_{ij}|.
$$
得到
$$
 -\sum_i\chi(u_i/f_i) F_i\cdot v_i
     \le C P_0-c_1(A_{c,0}+A_s+B_w)+(\delta+o_\gamma(1))N_* .     \tag{4}
$$
用的是 $l=2l_+-|l|$。具体地，$A_{c,0}$ 范围用 CellWork §2 (c)，整个固定缓冲有 $\theta=0$。$A_s$ 中若 $\theta\ge1/2$，用外侧短排系数，若 $\theta<1/2$，原胞元图的格邻有长度至少 $.1$ 的中部面段，且内侧压力有 $c r_{ij}$ 的下界。此处 $\theta$ 在任一固定半径内振幅为 $o_\gamma(1)$，所以 $c_1$ 取成独立于 $\gamma$ 的常数。墙标记直接用 ShortExterior 的系数。外图的支撑费用按 SparseOpenings 定理 1 的近接触行费用计算，在匹配区大网格时所有格边距至多 $1.01$，标记墙距至多 $.05$。

## 3. 吸收时不恢复长排横边

令
$$
  M=A_{c,0}+A_s+B_w+\sum_{u_i\le3f_i}|v_i|,\qquad
           P=P_0+P_{\rm in}
$$
其中 $P_{\rm in}$ 用 AdaptiveBand §3 的变带宽短弦。那些弦的两端 $a=o(1)$。由该文 (6)，
$$
 A_c\le A_{c,0}+C(P_{\rm in}+V).
$$
同式末行的 $C(L^{-1}+T^{-1})N$ 可用 $N_*$ 替换 $N$，因为所有涉及的扩大块距孔为 $o(m)$，只用了 $A_c$。$L,T$ 为该文射线的两个常数。

还要证明 $V\le C M+o_\gamma(1)N_*$。取在 $u/\ell\le\gamma/3$ 为一、$u/\ell\ge .44\gamma$ 为零的线性截断乘 $v$ 得 $v^c$。对 $v^c$ 用 AdaptiveBand (7) 首式。所有非零的 $A_{\rm out}$ 项的点对都在 $A_{c,0}$ 的范围。截断差乘速度所多付的量至多
$$
                   C\sum_{a_i\ge\gamma/3-O(1/m)}|v_i| .
$$
因为发生变化处 $r_i\le C\gamma m$，步差为 $O(1/(\gamma m))$，重数有界。这个和由 ShortExterior (2) 的证明原样估计，该处已经留出 $.31\gamma$ 的余量。墙标记系数可取参考标记乘 $m$，三段下界充分，$v^c$ 在墙带为零。故 $V(v^c)$ 的界成立。$V(v-v^c)$ 也用 ShortExterior (2)。由此
$$
                      N_*\le C_2(M+P)+o_\gamma(1)N_* .            \tag{5}
$$
应用 AdaptiveBand (6) 末行取 $\beta_i=1-\chi(u_i/f_i)$，合并 (4) 有
$$
 W(v)\le C P-c_2 M+
       \big(\delta+C/L+C/T+o_\gamma(1)\big)N_* .
$$
先按 (5) 确定的绝对倍数选 $\delta,L,T$，再选局部标记精度、密度阈值、带宽的斜率上限及下限常数。所有新付费弦的长度上界和带宽引理的支撑费用不依赖 $\gamma$。对每个固定 $\gamma$，用网格充分大吸收余项。正项取并集得到 (1)。用 SparseOpenings §3 的实际改箱公式即得 (2)。$\square$

## 4. 九窗反向检验

在同一组九窗取共同的 $\gamma$，再取共同 $z$。令 $\mathcal G_j$ 为 $0<D_j<z$ 的正则部分，$H_{j,z}$ 只数开窗内部跳过层与 $(0,z)$ 的交长。$\mathcal L$ 允许在每个正则点、每条最优支分别选取。以 $\mathcal P_{*,j}$ 表示满足 (1) 及长度、标记限制的全部合格行集与支上的
$m_j^{-1}\sum_{\mathcal L} w_e(s_e')_+$ 的下确界。这里可固定 (1) 上的常数，把当前费用界放宽为 $C'm_j$，由 $1\le d\le C''$，仍有相同形式。可逐条半代数支取合格行集的最小值。只须验证固定余量处的有限标号匹配、长度与费用条件、保留方向及全称速度不等式，它们用 $u,K,r$ 均为半代数。若对所有支取下确界，也可放宽到全局最优图形的切锥中第一坐标为一的向量 $(1,v)$。该条件由沿图形的差商趋近定义，仍为半代数。在 $F_n$ 正则处每个这种 $v$ 都有同样的得分导数，故 (2) 依旧成立。由 (2) 得
$$
      9z-\sum_j H_{j,z}\le C\sum_j\left(h_j/m_j+
                              \int_{\mathcal G_j}\mathcal P_{*,j}\,dE\right).
                                                                    \tag{6}
$$
开窗左端用右迹，右端取闭值。没有用选图的导数。特别是无跳时，扣掉上述全部外部长排横边的开隙以后，剩余预算积分依然至少 $9z/C-o(1)$。对任一摄动阈值 $m^\nu$，$0<\nu<\xi$，还可把积分中的 $(s_e')_+$ 换为 $(s_e'-m^\nu s_e)_+$，另付 $O_\gamma(n^{-(\xi-\nu)/2})$，由 (1) 首式及 $d=O(1)$。

这对尚未完全接触的长排也有约束。已经全接触的排，其横边原本就有 $s_e'=0$。不能用 (6) 说整链在真实压力分解中的弯曲功消失，也不能把短排横边同时删掉。若两族斜步、短排横步、外墙与剩余孔层足以张开，(6) 仍允许九窗全部连续。

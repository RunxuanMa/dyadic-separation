# 用两族斜截线估计有体力的孔尖起始项

要在 [GrowingFace (1)](GrowingFace.md) 使用小半径，需要孔顶下方一层很薄的横带上的**实际**竖力。此项不能用自应力的中心面消去。下面从 [CollarStress](CollarStress.md) 的六个局部估计出发。每侧用两个略微倾斜的方向，分别控制垂直于该方向的截线上沿该方向的荷载。最后用两个平方项支付真正的竖直分量平方。

## 1. 结论

取 CollarStress 定理 1 的所有假设，密墙水平。把当前连续孔 $K_{\alpha n/\ell^2}$ 记为 $K$。用中心坐标 $(\xi,y)$，$w=y/s,\ s=\sqrt3$，$D=\max_K w$。本篇 $a$ 为孔尖横半径。取充分小的固定 $\lambda>0$ 和充分小的 $a>0$，允许 $a$ 依赖 $m$。设
$$
               h=\lambda a^2,\qquad
               \tau=\sqrt{\frac{d}{ma}},\qquad \tau\le h .
$$
记 $I$ 为 [GrowingFace §1](GrowingFace.md) 的起始项，
$$
               I=\frac2h\int_{D-5h/2}^{D-2h}
                       \lambda_m(w)\{|\xi|\le12a\}\,dw .
$$

**定理 1**　任给固定 $N>0$，有
$$
             \boxed{\qquad I\le C_N\{M(a^3+\tau)+m^{-N}Y\}.\qquad}       \tag{1}
$$
孔底用反射。常数可依赖 $\lambda$ 和固定紧参数带。特别地 $d=O(1)$ 时，仅就这个起始项，可取 $a=m^{-1/7}$，得到 $I=O(Mm^{-3/7}+m^{-N}Y)$。本篇不对 $\tau\le h$ 以外作结论，也没有将这一横带的估计直接外推到孔顶以上。

## 2. 从上尖通向右侧测力弧

用正曲率及反射对称性，将孔的上边界写成 $y=b(\xi)$，$b(0)=sD$。考虑从 $\xi=0$ 到外法向为 $(1/2,\sqrt3/2)$ 之处及其稍右的一段。取右端附近的闭区间 $[t_1,t_2]$，长度有固定正下界，在其上法向与该晶向的角距小于 $10^{-5}$。可在 $0\le \xi\le t_2$ 及其稍大范围内取
$$
       c\xi\le-b'(\xi)\le C\xi,\qquad |b'|<.7
                         \quad(\xi\ge0).                          \tag{2}
$$
在图的固定小管内 $z=y-b(\xi)$ 与有向距离 $\delta$ 同号且可比。由 [EdgeDecay (4)](../../paths/EdgeDecay.md)，在这个管内的原站点有 $z\ge-C\sqrt d/m$。可以把图延伸到左右各有固定余量的位置。

先取下列两个向量之一和相应的坐标，
$$
        c_\kappa=(\kappa,1),\qquad
        \kappa=\kappa_0\ \text{或}\ 2\kappa_0,\qquad
        \kappa_0=\epsilon h/a,\qquad p=y+\kappa\xi ,
$$
其中 $\epsilon$ 是充分小的固定正数，例如再要求 $26\epsilon<s/4$。对 $t_1\le t\le t_2$，选取站点集 $S(t,\kappa)$ 如下。

* 在 $0<\xi<t$ 及上图的固定小管内，以 $\xi\le13a,\ p\le sD-s h$ 的全部站点为种子。
* 在该区域中沿任何单位接触走任意有限步，每步要求 $c_\kappa\cdot d_e\le0$。取所达全部站点，含起点。

这些点全有 $p\le sD-s h$。从 (2) 及 $z\ge-C\sqrt d/m$ 得
$$
           \xi\ge c_1 a,\qquad c_1>0\ \text{只依赖固定参数}.       \tag{3}
$$
事实上 $\sqrt d/m=o(h)$，而 $sD-b(\xi)\le C\xi^2$。以下 $a$ 的小上限可在固定 $\lambda,\epsilon$ 后选择。

**引理 2**　有一致的 $C_2$，使 $S(t,\kappa)$ 包含在下列两区的并中，
$$
 \{0<\xi\le14a,\ |z|\le C_2 h\}
      \quad\cup\quad \{0<\xi<t,\ |z|\le C_2\tau\}.                 \tag{4}
$$
特别地，除 $\xi=t$ 处外，实际从 $S$ 到外点的接触都有 $c_\kappa\cdot d_e>0$。

**证明。** 取足够小的常数 $\epsilon_1>0$，使 $\epsilon_1 a<\kappa/10$，并小于 $cc_1 a/10$，其中 $c$ 如 (2)。在 $z>\tau$ 的段上，除去 [CollarStress (2)](CollarStress.md) 中角误差 $\epsilon_1 a$ 的圆盘，方向限制使允许的步只能近于向左横步或两种向下斜步。确实，右横步的 $p$ 增量严格为正，向上斜步同样如此。在左横步上用 (2)–(3) 和中值定理得 $z$ 严格减小。在向下斜步上，$\ell\Delta z\le-.4$。因此所有这些步满足
$$
                 \Delta z\le -c_2(\Delta \xi)_+ .                 \tag{5}
$$
从两端 $z>\tau$ 到中点的变化为 $O(1/\ell)$，所以覆盖中可取物理距离 $c_3m\tau$。例外圆盘总半径除以 $\ell$ 至多为
$$
                         C d/(m\tau a)=C\tau .
$$
从任一所达点回看它的行程。若最后到过 $z\le\tau$，从此处向后略去第一步的 $O(1/\ell)$，按 CollarStress §3 的首末遇盘方法跳段。净增量至多 $C\tau$，故该点 $z\le C'\tau$。否则从种子开始应用同一方法。种子 $z\le C a^2\le C' h$，由 (5) 及被跳过段的净增量界，所得点 $z\le C'' h$，且
$$
          \xi_{\rm end}-\xi_{\rm seed}
               \le C(z_{\rm seed}-z_{\rm end}+\tau)\le C'h.
$$
因 $h=\lambda a^2$，可令 $C'h<a$。得到 (4)。常数在缩小管宽和 $a$ 的容许上限前选好，几何估计只用固定图块上的比较常数。故不能从管的人工上下边离开，(3) 也排除从左端离开。最后结论由可达性即得。$\square$

## 3. 在末端选一条截线

由 (4)，在 $\xi\in[t_1,t_2]$ 起点距截线至多 $1/\ell$ 的离开边，若跨过选择的 $\xi=t$，整条边都在 $U_e(C_3\tau)$ 内，$e=(1/2,\sqrt3/2)$。这里微调端点留出固定法向余量，横距至弧上投影点的误差为 $O(\tau)$。常数 $C_3$ 同时适于两种 $\kappa$。$\tau\ge\sqrt{d/m}$，而 $\tau\le\lambda a^2$ 和 $d\le\ell^{\epsilon_*}$ 给 $C_3\tau\le m^{-\gamma}$，例如可取 $\gamma=1/3$。这是因为 $a^5\ge d/(\lambda^2m)$，故 $\tau\le C(d/m)^{2/5}$。

在 $[t_1,t_2]$ 积分所有这些管内边跨竖截线的荷载，不论是否在 $S$ 内。每边贡献至多 $l_e/\ell$，所以由 CollarStress (1) 可以选一条共同的 $\xi=t$，避开顶点，全部这些截线荷载之和至多
$$
                         C_N(M\tau+m^{-N}Y).                       \tag{6}
$$
亦可先只在该区间中间一半取 $t$，计入区间两端的定宽缓冲。选完后按第 2 节定义 $S$，没有依赖 $t$ 的积分选择问题。

## 4. 斜截线求和

由 (4)、分离及 $1/m\ll\tau$，集合 $S$ 中 $\sum |f_i|\le C M(a h+\tau)$。取任一不经过站点的水平值 $v$（指 $p$ 的水平集），在 $S\cap\{p<v\}$ 上相加 $c_\kappa$ 方向的平衡式。所有外出接触在这个方向非负，唯一可能的例外在 (6) 中。内图跨 $p=v$ 的贡献因此满足
$$
             \sum_{e\subset S,\ e\ {\rm 跨}\ p=v}
                        l_e |c_\kappa\cdot d_e|
                  \le C_N\{M(a h+\tau)+m^{-N}Y\}=:W_N .           \tag{7}
$$
记 $\mathcal A$ 为遇到 $|\xi|\le12a,\ D-5h/2\le w\le D-2h$ 且交点在右半边的实际接触。由 (2)、孔内排除和 $1/\ell=o(h)$，这样的边两端横坐标都在 $(0,13a)$，两端都在图的小管内，且
$$
                     sD-3s h<p<sD-s h .
$$
因此两端都是种子，不论选哪一个 $\kappa$。在此长 $2s h$ 的区间上积分 (7)，得到
$$
            \frac1\ell\sum_{e\in\mathcal A}l_e(c_\kappa\cdot d_e)^2
                                      \le 2s h W_N .
$$
即使 $c_\kappa\cdot d_e=0$，该边也不引起误差。由
$$
          d_{e,y}=2c_{\kappa_0}\cdot d_e-c_{2\kappa_0}\cdot d_e
$$
使用两次上界，常数不含 $1/\kappa_0$。左侧水平反射后同理。按水平线切片，$\lambda_m(w)\,s\,dw$ 正是 $(\Sigma_m)_{yy}$。给每边计整段、除以 $h$ 后即得 (1)。$\square$

**端点与力的性质。** (7) 用局部力的绝对值，没有假定得分梯度恰好沿连续势的法向。中心面只可用于自应力，本篇没有用到它。起始带故意留在极点以下；若将上界改到 $w=D$，(3) 已无法保证，(5) 也可能失效。

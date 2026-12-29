# 孔尖带内短横段的竖力

[ClampedCuts](ClampedCuts.md) 在高度 $a^2$、横宽 $a$ 的孔尖矩形上控制每条横截线。这里保持这段高度，只计横宽 $b\le a$ 上的竖力。为使体力按短段面积付费，远离中心线的小块必须各自在孔边取得起始截力。

## 1. 结论

采用 [ShellPressure §1](ShellPressure.md) 的参数和非负平衡，$P_*=(B_x+F)/m^2,\ Y=B_y+F,\ M=m^2\max|f_i|$。本篇只需 $d$ 有界，孔面积在固定小正紧带中。用 $\xi,y$ 表示单位方形以中心为原点的坐标，$y_*$ 为当前孔的最高位置。令 $0<\zeta<.01$ 固定，取
$$
              m^{-1/8}\le b\le a\le m^{-\zeta},\qquad
                        a^2/b\le m^{-\zeta/2}.
$$
本篇 $b$ 表示横向尺度。$L=\log(2m)$。横截线测度记作 $\lambda(y)$，在实际高度 $y$ 的每个交点放 $l_e |d_{e,y}|$，如常避开站点。

**定理 1**　固定 $C_0,N>0$。若 $|\xi_0|\le C_0 a$，在
$$
          y_*-b^2\le y\le y_*+C_0 a^2
$$
有
$$
   \boxed{\quad
      \lambda(y)\{|\xi-\xi_0|\le b\}
           \le C\big(M b a^2+ L b^{-4}P_*+m^{-N}Y\big).\quad}    \tag{1}
$$
也可用下尖的反射版本。常数可依赖 $C_0,N,\zeta$，与两个尺度及截线无关。横段宽度取任意固定倍时可用有限覆盖。特别地，式中体力部分的系数是 $b a^2$，不必取 $a^3$。

## 2. 偏离中轴的小块的起始带

沿用 [StartingCuts §2](StartingCuts.md) 的图，写作 $y=f(\xi)$，其中 $f(0)=y_*$，$c\xi\le-f'(\xi)\le C\xi$，$|f'|<.7$ 直到固定测力区间 $[t_1,t_2]$ 及其稍右。只看右侧。令 $v=\xi_0\ge K b$，$K$ 为充分大固定数，$H=v b$。取大固定数 $C_1$ 后再取 $K$。在
$$
    |\xi-v|\le 13b,\qquad
           f(v)+(C_1-2)H\le y\le f(v)+(C_1+2)H                     \tag{2}
$$
内有
$$
               H\le y-f(\xi)\le C_2 H,\qquad
                             y\le y_*-c_2 v^2
$$
由中值定理和曲率界，$c_2>0$ 与 $K$ 足够大后的选择无关。以 (2) 中部的带为起始带，断言
$$
 \frac1{H}\int_{f(v)+C_1H}^{f(v)+(C_1+1)H}
              \lambda(y)\{|\xi-v|\le 12b\}\,dy
             \le C\left[M(v b^2+\tau)+m^{-N}Y\right],
                  \qquad \tau=\sqrt{d/(mv)} .                     \tag{3}
$$
此处 $\tau=o(b^3)$，因为 $d$ 有界且 $m b^7\to\infty$。也有 $\tau\ge\sqrt{d/m}$ 和 $\tau\le m^{-1/3}$。

取 $c_\kappa=(\kappa,1)$，$\kappa=\varepsilon v$ 或 $2\varepsilon v$，$\varepsilon>0$ 为充分小的固定数。以 (2) 中所有站点为种子，在 StartingCuts 的右侧管内、$0<\xi<t$，$t\in[t_1,t_2]$，沿 $c_\kappa\cdot d_e\le0$ 的任意接触行走，所达集合含种子记作 $S$。整个行程有
$$
       y+\kappa\xi\le y_*-c_2 v^2/2,\qquad \xi\ge c_3 v .
$$
第一式在种子处成立，沿途保持。第二式由 $y-f(\xi)\ge-C\sqrt d/m$ 和曲率得出，故不能从 $\xi=0$ 离开。

写 $z=y-f(\xi)$。当两端 $z>\tau$ 时，用 [CollarStress (2)](CollarStress.md) 把晶向角误差超过 $c_4v$ 的边及其端点盖在例外圆盘内，$c_4$ 固定充分小。半径和按单位方形计为 $O(d/(m\tau v))=O(\tau)$。在不遇盘的步上，允许的方向仅为近左横向或两个近下斜向。此时有更强的下降式
$$
                   \Delta z\le -c_5 v\,|\Delta\xi|.               \tag{4}
$$
事实上近左横向的竖增量至多 $C c_4 v/\ell$，横移向左且模大于 $.9/\ell$，用 $-f'\ge c c_3 v/2$，取 $c_4$ 足够小即得。近下斜向有 $\ell\Delta z\le-.4$。

若一条行程到过 $z\le\tau$，由最后一次离开这一区域后开始，略过第一步，按首遇坏边至最后一次使用同盘的规则跳段。每盘最多用一次，所有跳段的 $z$ 和 $\xi$ 净改变量绝对值之和为 $O(\tau)$。由 (4) 可知终点 $z\le C\tau$。若始终 $z>\tau$，从种子开始用同一方法，(4) 还给出
$$
                  |\xi_{\rm end}-v|\le 13b+C(H+\tau)/v\le C b .
$$
于是 $S$ 在 $|\xi-v|\le Cb,\ |z|\le CH$ 的小块及 $|z|\le C\tau$ 的管的并中。这一证明适用于每个行程前缀，因而也排除穿出人工管界。按分离，
$$
                        \sum_{i\in S}|f_i|\le C M(v b^2+\tau).
$$
这里小块的宽度按 $b$ 计。若只用 StartingCuts (5) 的单边横移估计，则可能一直计到中轴附近。

在 $\xi=t$ 处离开的边必须位于测力弧的 $O(\tau)$ 管内。由 CollarStress (1) 在 $[t_1,t_2]$ 平均选择一条共同的 $t$，这些边的总荷载至多 $C_N(M\tau+m^{-N}Y)$，取固定小一点的厚度指数即可。其余向外边都有 $c_\kappa\cdot d_e>0$。在 $S$ 中按 $y+\kappa\xi$ 取下方子集，平衡给出每条斜截线的内部截力上界，正如 StartingCuts (7)。与 (3) 的积分范围相交的边两端都在种子内，且斜坐标范围长度 $O(H+\kappa b)=O(H)$。对两种斜向分别积分，用 $d_{e,y}=2 c_{\varepsilon v}\cdot d_e-c_{2\varepsilon v}\cdot d_e$ 即得 (3)。没有给体力附加任何方向条件。

## 3. 由起始带到任意截线

对 $v\ge K b$，从 (3) 的起始带出发，目标横段放宽至半宽 $4b$。从内向外做有限层嵌套。具体可令 $0\le u\le1$，取
$$
    |\xi-v|\le (4+4u)b,\quad
    f(v)+(C_1+1-u)H\le y\le y_*+(C_0+1+u)a^2 .
$$
下界小于 $y_*-b^2$。对 $u<u'$，起始线在两个下界之间按 (3) 的平均值选取，截力至多 (3) 右侧乘 $C/(u'-u)$。所有横过渡区有至少 $c b^2$ 的离孔余量。事实上整个起始带在 (2) 范围内，此处往上只会增大竖向余量。所有矩形的纵长至多 $C a^2$。

若 $|\xi_0|\le Kb$，选足够大的固定 $K'$，从以中轴为心、横尺度 $K'b$ 的 [StartingCuts (1)](StartingCuts.md) 起始带出发，高度参数为 $\lambda (K'b)^2$，$\lambda$ 先取充分小，再选 $K'$ 使目标范围的下界 $y_*-b^2$ 也在起始带上方。用 [ClampedCuts §2](ClampedCuts.md) 的横区间和底界，顶界改成 $y_*+(C_0+1+u)a^2$。因 $\lambda$ 小，两侧横过渡区仍离孔至少 $c b^2$。此时起始项至多 $C(M b^3+m^{-N}Y)$。

两种情形都沿用 ClampedCuts 的截断真高度及水平测试。令 $Z_u$ 为相应矩形截力上确界。说明改动高度后各项的系数。取固定差 $u'-u$，横截断的一、二阶物理导数分别为 $O(1/(mb))$ 和 $O(1/(mb)^2)$。体力模之和至多 $C M b a^2$。带竖投影绝对值至少 $1/2$ 的边，其荷载和至多 $C m a^2 Z_{u'}$，故给 $C(a^2/b)Z_{u'}$。与格相离的近横向边仍只在 [ChainBlocks (3)](ChainBlocks.md) 标出的 $(C L/b^2)^2$ 个行列相交箱内。按 ClampedCuts (5) 逐边付 $C Z_{u'}/(mb)$，其余二阶项连同所有干净横边按列上确界求和给 $C L b^{-4}P_*$。两条横截线的部分边误差是 $O((mb)^{-2}Z_{u'})$。于是
$$
       Z_u\le C\big(M b a^2+ L b^{-4}P_*+m^{-N}Y\big)
        +C\left(\frac{a^2}b+\frac{L^2}{m b^5}
                           +\frac1{(m b)^2}\right) Z_{u'} .
$$
括号按假设有固定幂次节省。等分 $[0,1]$ 为充分多的固定份，使用 $Z_1\le Y$，证得 (1)。$\square$

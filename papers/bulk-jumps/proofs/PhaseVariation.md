# 长短排横移的时间变差受面上的高度导数控制

本篇使用 [SlowTrace](SlowTrace.md) 的**原网**而非重铺比较网。$t$ 表示向内时间，$I$ 是任一完整带的内部时间区间，外侧可到真墙，内侧留固定正余量。先取两端为长排，用 [SlowTrace §3](SlowTrace.md) 切出好带和坏带。设 $h=1/(2m)$，$s=\sqrt3$，$U_j(x),V_j(x)$ 为第 $j$ 条实际排在归一化横坐标 $x\in[0,1]$ 的横移和向内高度（均除以 $g$），在各格位的最近点胞上为常数。

## 1. 一个变差测度

取
$$
 d\Lambda_m=\sum_{j:\ {\rm 好隙}} |U_{j+1}(x)-U_j(x)|\,dx\,\delta_{t_j},
                 \qquad t_j=jh,                                  \tag{1}
$$
好隙是好带中相邻排之间的排隙。同一个 $x$ 在两排读到的格位横坐标相差 $h$。在任一弱极限 $d\Lambda$ 上有
$$
   \boxed{\quad d\Lambda=L(x,t)\,dx\,dt,\qquad
       0\le L\le s(\partial_t^a v+|\partial_x^a v|)
                         \le 2s\,\partial_t^a v\quad\text{a.e.}\quad} \tag{2}
$$
这里 $v$ 是完整带的极限场。最后一个不等式只用锥序，未用 [HeightTangents](HeightTangents.md) 的等号。

**证明。** 先沿时间把原子均摊到一个排隙，并在逐排用 $s_j=\sup |U_j|$。好带的 $\sum s_j$ 在时间上一致可积。因此 (1) 的均摊密度被一个仅依赖时间、在一维一致可积的函数控制，二维也一致可积。事实上对一个小面积集在控制函数小于 $C$ 处用 $C$ 乘面积，余部用一维尾。均摊不改变弱极限，得第一项。

取远离两墙的非负光滑权 $\psi$，令
$$
 C_j=\int\psi U_j,\qquad D_j=\int\psi V_j .
$$
用 [VerticalWork (5)](VerticalWork.md) 乘 $\psi$ 积分。每一斜向 $\varepsilon=\pm1$ 把 $x$ 移至 $x+\varepsilon h$，在最近点胞上此关系准确。移回权函数并展开，得
$$
  \varepsilon(C_{j+1}-C_j)+s(D_{j+1}-D_j)
         -\varepsilon s h\int \psi' V_{j+1}
           \ \ge -O_\psi(hs_{j+1}+h^2+g(s_j+s_{j+1})^2).
$$
于是对**每一排隙**，包括坏隙，
$$
  |C_{j+1}-C_j|\le s(D_{j+1}-D_j)
        +s h\left|\int\psi' V_{j+1}\right|
        +O_\psi(hs_{j+1}+h^2+g(s_j+s_{j+1})^2).                  \tag{3}
$$
误差由 $\sum s_j=O(1)$ 合计 $o(1)$。可用右端在全部排隙之和控制左端只计好隙的和，允许逐隙乘非负测试权。

取 $\psi(y)=\eta_\delta(x-y)$ 为固定尺度的光滑非负卷积核，积分一、支撑半径 $\delta$。在内紧集上将 (3) 乘时空非负光滑检验 $\phi(x,t_j)$，再对 $x$ 积分、对 $j$ 求和。第一项由时间分部与强收敛，趋于 $s$ 倍的 $\partial_t v$ 对横向卷积后测试权的积分。第二项由 $V$ 的强收敛，趋于 $s\int\phi|\partial_x(\eta_\delta*v)|\,dx\,dt$，可用 $s\,\eta_\delta*|\partial_x v|$ 作测度上界。这里 $v$ 是局部 BV，两个星号均只卷横坐标。左边只计好隙时，与 $\int\phi\,d\Lambda_m$ 相差至多
$$
           2\|\phi\|_\infty\delta\sum_j \operatorname{TV}_x U_j
                       =O(\delta)
$$
由 VerticalWork (4)。先取 $m$ 极限再令 $\delta\downarrow0$，得到 $\Lambda\le s(\partial_t v+|\partial_x v|)$。$\Lambda$ 对面积绝对连续，可以去掉右边全部奇异部分。它在边墙和时间端点也无原子。证毕。

## 2. 可以怎样取样

对任意固定非负光滑 $\psi$，$\int\psi=1$，所取好隙上
$$
        \sum_{j:\ {\rm 好隙}}\phi(t_j)|C_{j+1}-C_j|
            \le\int\phi(t)\psi(x)\,d\Lambda_m                     \tag{4}
$$
对连续 $\phi\ge0$ 成立。下一篇 [LocalSlant](LocalSlant.md) 使用 (4)，通过水平力平衡把实际接触路径上的斜功转到一个任意选的小空间区间读数。这里 (2) 自身没有沿任何单路作迹。

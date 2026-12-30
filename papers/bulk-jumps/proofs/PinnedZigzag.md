# 平面三角格附近任意多层的连续开启

这是反方向的局部例子。外部站点从始至终**固定在同一坐标**，没有给它们指定随参数变化的速度。内部 $d$ 个点在给定邻域中任意重排。初始构型可以任意接近完整三角格的一部分。要求的距离从 $1$ 增到 $1+\tau$，末点位移的主幂是 $2^{-d}$。邻域内严格最优性由单边距离不等式直接证明，允许丢掉任意接触。后文把邻域条件去掉，仍保留外部固定条件。

## 1. 点与全部近邻

取 $\alpha=\sqrt3/2$，$e(\theta)=(\cos\theta,\sin\theta)$，$J$ 为逆时针直角旋转。$d\ge2$，$0<\epsilon$ 充分小。设
$$
 E_i=\begin{cases} e(0),&i\ {\rm odd},\\e(-2\pi/3+\epsilon),&i\ {\rm even},\end{cases}
 \qquad N_i=\begin{cases}-JE_i,&i\ {\rm odd},\\ JE_i,&i\ {\rm even}.\end{cases}
$$
于是 $E_i\cdot N_{i-1}=\gamma=\sin(2\pi/3-\epsilon)>.8$ 对 $i\ge2$ 成立。置
$$
 \begin{split}
 x_0&=(-1,0),\qquad x_i=x_{i-1}+E_i,\qquad R_i=x_i+E_i
                                          \quad(1\le i\le d),\\
 C&=e(\pi/3+\epsilon),\qquad R_0=x_2-e(\epsilon/2).
 \end{split}                                                       \tag{1}
$$
可动点为 $x_1,\ldots,x_d$。其余为固定点。$x_i$ 与 $x_{i-1},R_i$ 是一直线上的相继单位步。另记 $B_1=C$，$B_i=R_{i-2}$ 对 $i\ge2$。有
$$
           |x_i-B_i|=1,\qquad (x_i-B_i)\cdot N_i>.7 .               \tag{2}
$$
这组挡点用来禁止另一支。

核对短距离。令 $D=(1/2,-\alpha)$。$\epsilon=0$ 时用整数格标号 $(s,j)$ 表示 $s(1,0)+jD$。此时 $x_0=(-1,0)$、$C=(1,-1)$、$R_0=(-2,1)$（此句均为标号）。其余标号为
$$
 \begin{array}{c|cc}
    &x_i&R_i\\ \hline
      i=2j+1 &(0,j)&(1,j)\\
      i=2j   &(-1,j)&(-2,j+1).
 \end{array}                                                       \tag{3}
$$
对相邻两排和同排逐项比较。除了相继步、$x_iR_i$、(2) 以外，原来的单位对恰为
$$
     x_i x_{i-2}\ (i\ge2),\quad R_i R_{i-2}\ (i\ge3),\quad
                     R_2 R_0,\quad R_0 x_0,\quad C R_1 .
$$
前两组的长度是 $|E_i+E_{i-1}|$，第三组是 $|E_2+e(\epsilon/2)|$，最后两组的向量可取 $E_1+E_2-e(\epsilon/2)$ 和 $C-E_1$。在零处的长度右导数均至少 $\alpha/2$，所以全比一大至少 $c\epsilon$。其余点对在零处距离至少 $\sqrt3$，取 $d\epsilon$ 充分小即可。特别是固定点间的距离严格大于一。$\epsilon=0$ 本身不可用于此结论。

## 2. 明确的一条可行支

令 $\Delta=(1+\tau)^2-1$，$u_0^*=0$。逐点取到前一实际位置和 $R_i$ 距离均为 $1+\tau$ 的两圆交点。在式
$$
 \begin{split}
 D_i&=2E_i-u_{i-1}^*,\qquad
    N_i^*=\begin{cases}-JD_i/|D_i|,&i\ {\rm odd},\\
                          JD_i/|D_i|,&i\ {\rm even},\end{cases}\\
 u_i^*&=\tfrac12u_{i-1}^*+
       N_i^*\sqrt{\Delta+E_i\cdot u_{i-1}^*-|u_{i-1}^*|^2/4},
                      \qquad x_i^*=x_i+u_i^*                      \tag{4}
 \end{split}
$$
中选定向 $N_i$ 一侧的交点。写 $u_i^*=a_i^*E_i+t_i^* N_i$。

有绝对小常数 $\rho_0>0$。取 $0<\rho\le\rho_0$，从零起沿 (4) 走到第一次有某个 $t_i^*=\rho$，记此时参数为 $\tau_\rho$。在整段有
$$
 \begin{split}
  &t_1^*=\sqrt\Delta,\quad t_i^*\ge0,\quad
  |a_i^*|+\Delta+t_{i-1}^*\le C(t_i^*)^2,\qquad t_0^*=0,\\
  &t_d^*(\tau_\rho)=\rho,\qquad
       (c\rho)^{2^d}\le \tau_\rho\le(C\rho)^{2^d}.                 \tag{5}
 \end{split}
$$
常数不依赖 $d$。固定 $d,\epsilon$，$\tau\downarrow0$ 时
$$
                 t_i^*\sim \gamma^{\,1-2^{1-i}}\Delta^{2^{-i}}.     \tag{6}
$$

**证明。** 在小邻域，上一步若 $t=t_{i-1}^*>0,\ |a_{i-1}^*|\le 2t^2$，则根内为 $\Delta+\gamma t+O(t^2)$，$N_i^*=N_i+O(t)$。因此 $t_i^*\asymp\sqrt{\Delta+t}$。到 $R_i$ 的等式给 $2a_i^*=(a_i^*)^2+(t_i^*)^2-\Delta$，所以小邻域内 $|a_i^*|\le2(t_i^*)^2$，这里取 $t_i^*\ge .9\sqrt{\Delta}$ 即够。如此从 $i=1$ 逐次推导，只要所有 $t_i^*\le\rho$ 就有 (5) 第一行，且正参数根内始终严格正。由连续延拓必能达到某个 $t_i^*=\rho$，否则仅第一步就矛盾。缩小 $\rho_0$ 使正值时 $t_{i-1}^*\le t_i^*/2$，故首先到达的是 $d$。由 $\Delta=(t_1^*)^2$ 及 $c(t_i^*)^2\le t_{i-1}^*\le C(t_i^*)^2$ 对 $i\ge2$ 逐项代回得末式，$\Delta$ 与 $\tau$ 的固定倍数计入常数。固定深度时逐次取首项得 (6)。$\square$

当 $\tau_\rho<c'\epsilon$ 时上面的支满足 (1) 全体点的距离约束。到挡点的投影增加至少 $.6 t_i^*$，足以支付 $\Delta$。$x_i x_{i-2}$ 的向量在 $N_i$ 上投影大于 $.7$，旧端移动为 $O((t_i^*)^2)$，故不会缩短。各固定点对的余量已核对，远对由小位移保证。若另有外部点，还需分别核对外部间距。

## 3. 所有邻域竞争者的单向比较

**定理 1**　有绝对小常数 $r>0$，对 $0\le\tau\le\tau_\rho$，取 $\rho$ 充分小于 $r$。任意可行的 $x_i+u_i$ 满足 $|u_i|\le r$ 时，写
$$
    u_i=a_i E_i+t_i N_i,\qquad
    z_i=a_i-a_i^*,\quad s_i=t_i-t_i^*,\quad u_0=0,\quad s_0=0 .
$$
则一致有
$$
    \boxed{\qquad s_i\ge0,\qquad
                |z_i|+s_{i-1}\le C r s_i\quad(1\le i\le d).\qquad} \tag{7}
$$
特别地，若一个局部得分在移动这些点的邻域中每点的梯度模至多 $M$，与对应 $N_i$ 的内积至多 $-\kappa<0$，取 $r$ 充分小只依赖 $\kappa/M$，则 (4) 在该邻域内唯一最大。只须沿各短段有该上导数界，允许附加 Lipschitz 常数不超过 $\kappa/4$ 的单点项。这里的邻域比较指各标号满足各自的半径限制。

**证明。** 先独立证明每个竞争者都满足
$$
       t_i\ge0,\qquad |a_i|+\Delta+t_{i-1}\le C t_i^2 .             \tag{8}
$$
归纳可一直使用 $|a_{i-1}|\le C_1 t_{i-1}^2$，其中 $C_1$ 固定充分大。由两圆外侧的条件，
$$
 2a_i\le |u_i|^2-\Delta,\qquad
 2a_i\ge2E_i\cdot u_{i-1}+\Delta-|u_i-u_{i-1}|^2 .
$$
后式右侧至少 $t_{i-1}+\Delta-2|u_i|^2$，因为 $E_i\cdot u_{i-1}\ge .8t_{i-1}-C_1 t_{i-1}^2$，$r$ 可在 $C_1$ 后取小。首点不含前驱项。合并并吸收 $a_i^2$ 得绝对常数的 (8) 大小界，取 $C_1$ 大于该绝对常数。对 (2) 用距离不等式，$(x_i-B_i)\cdot u_i\ge-|u_i|^2/2$，从而 $t_i\ge-C t_i^2$，即 $t_i\ge0$。

减去 (4) 的两个长度等式。记 $H_i=u_i+u_i^*-u_{i-1}-u_{i-1}^*$，则
$$
 \begin{split}
   (2-a_i-a_i^*)z_i&\le (t_i+t_i^*)s_i,\\
   (2+E_i\cdot H_i)z_i+(N_i\cdot H_i)s_i
                   &\ge (2E_i+H_i)\cdot(u_{i-1}-u_{i-1}^*).
 \end{split}                                                       \tag{9}
$$
$N_i\cdot H_i=(1+O(r))(t_i+t_i^*)$，由 (8) 和 (5)。右边在已知 (7) 的前一步后至少为 $s_{i-1}$，因为 $2E_i\cdot N_{i-1}\ge1.6$，$|z_{i-1}|\le C_2 r s_{i-1}$，首点直接为零。消去 $z_i$ 得
$$
          0\le s_{i-1}\le (2+O(r))(t_i+t_i^*)s_i .
$$
两高度之和为零时它们都为零。故 $s_i\ge0$，回代得 $|z_i|\le C(t_i+t_i^*)s_i$。取 $C_2$ 大于这里所需的固定常数，再取 $r$ 充分小，完成归纳。在 $x_i^*$ 到竞争点的线段上应用梯度上界，单点得分差至多 $-\kappa s_i+M|z_i|$，附加项也可吸收。求和即得严格性。$\square$

## 4. 角度的独立检查

[d 级整数检查](../certificates/pinned_zigzag.py) 在参考格上列出全部单位对，用整数格坐标核对 (2) 的零角投影和其余初始单位对的开启导数。还在若干有限深度用二进区间独立构造正参数圆交点，逐对核对非保持距离严格有余量，并用精确有理运算核对 (9) 的一维消元。所有深度的论证是上面的归纳，并不从抽样推出。后续的 [WindowPins](WindowPins.md) 处理外部保持不动时在整个正方形重新选择内部点的位置。

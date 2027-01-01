# 在孔外不用长排横边测量速度或得分功

使用 [AdaptiveBand §1](AdaptiveBand.md) 的 $u,K,r_i,F_i,V$。这里只考虑 $\ell=m+O(1/m)$，$\alpha k=m+O(1/m)$，$d=O(1)$，连续孔含于箱中心半径 $.05$ 的单位箱圆盘。任给充分小的固定 $\gamma>0$，假设在 $u\ge\gamma\ell/40$ 的外部有 [WallCalibration §1](WallCalibration.md) 的完整匹配，物理误差 $C_\gamma/m$，参考位置
$$
             Q_{ij}=(i/2,\alpha j),\qquad i+j\equiv \epsilon\bmod 2 .
$$
区域的固定倍格距缓冲可用稍小余量。近墙仍以参考墙标记，不要求实际贴墙。以下的 $m$ 下界与 $o_\gamma(1)$ 允许依赖 $\gamma$ 和匹配常数。没有下标的估计常数不随 $\gamma$ 缩小而增大。

## 1. 混合测量

仍以单下标表示站点。记 $a_i=u(X_i)/\ell$。参考格邻中，$\mathcal S$ 只取斜边与短排横边，并要求两端 $a\ge\gamma/4$。按物理位置取
$$
 \begin{aligned}
 A_s&=\sum_{\mathcal S} r_{ij}|D_{ij}|,\qquad
 B_w=m\sum_{\text{墙标记}}|\nu_w\cdot v_i|,\\
 A_c&=\sum_{\substack{d_{ij}\le100\\ \min(a_i,a_j)\le\gamma/2}}
                                r_{ij}|D_{ij}|,\qquad
 N_*=V+A_s+A_c+B_w .
 \end{aligned}
$$
$A_c$ 只用近孔的点对。尤其在远处，不在 $N_*$ 中暗加长排横边的变化。实际和参考投影差分别记 $D_e,D_e^0$。

**引理 1。** 有
$$
 \left(\sum_{a_i\ge\gamma/6}|v_i|^2\right)^{1/2}
                    \le C_\gamma N_*/m,\qquad
      \sum_{\mathcal S}|D_e-D_e^0|\le o_\gamma(1)N_*/m .          \tag{1}
$$
**证明。** 用在 $u/\ell\ge\gamma/6$ 为一、在 $u/\ell\le\gamma/10$ 为零的分段线性截断乘速度，记为 $z$。填零到整个参考矩形。所有涉及非零值的斜边与短排横边离孔有固定余量，实际投影差绝对和至多 $C_\gamma N_*/m$，用 $A_s,A_c$ 及截断的 $O_\gamma(1/m)$ 步差。墙行同样成立。取包含所用位置的域 $u(Q_i)\ge\gamma\ell/15$，该域的固定格距厚边界只有 $O(m)$ 个格点，因为内边界为凸次水平集边界。由 [BoundarySquares (1)](BoundarySquares.md)，实际位移在该域的格邻差平方和至多 $C_\gamma/m$。由 [ShortObservations (1)](ShortObservations.md)，
$$
      \|z\|_2\le C_\gamma N_*/m+C_\gamma m^{-1/2}\|z\|_2 ,
$$
其中改变方向时用位移差与两端速度模的 Cauchy 不等式。吸收即得首式。第二式再用同一个平方和与首式。$\square$

**引理 2。** 外部速度满足
$$
               \sum_{a_i\ge\gamma/3}|v_i|
                    \le C(A_s+B_w)+o_\gamma(1) N_* .             \tag{2}
$$
系数 $C$ 不含 $1/\gamma$。

**证明。** 以下按参考位置除以 $\ell$ 计几何，记 $\xi=x-1/2,\ w=(y-1/2)/\sqrt3$，$o$ 是方心。在 $|w|\ge .04$ 的上下两个完整带，$r_i\ge c m$，对各带从近墙起用 ShortObservations 定理 1 及 (1)。得每排速度模和至多
$$
              C(A_s+B_w)/m+o_\gamma(1) N_*/m.                     \tag{3}
$$
上带反射，允许其靠墙排的相位与下带不同。

先控制距方心至少 $.08$ 的其余站点。对两族斜线分别选符号，走到刚进入 $|w|\ge .04$ 的一排。若 $|\xi|\le .30$，选与从最近连续孔点指向本站的法向点积非负的方向。整段离连续孔至少 $.03$，横向行程至多 $.081$。若 $|\xi|>.30$，两族都朝箱内走，横向余量也足够。途经所有的 $r$ 至少 $cm$。沿线用 (3) 的终点及投影差。任一终点或边在同一方向的反向格线上只可能被用 $O(m)$ 次，故这些站点的 $V$ 也由 (2) 右边控制。

对内盘中的**短排站点**，先处理 $a_i\ge .31\gamma$。沿最近连续孔点的外法向，取夹住它的两个相邻单位晶向，二者的法向投影都至少 $1/2$，平行时任取合格的相邻对。各走 $\lfloor .2\ell\rfloor$ 步，不碰墙。若用水平步，则一直在同一条短排上。终点距方心至少 $.11$。各步都在 $\mathcal S$，理由如下。若起点距孔小于充分小的固定倍 $\ell$，两向上的经验势方向导数都为正，由 [AdaptiveBand (2)](AdaptiveBand.md) 和连续势正法向导数，参考点代入的初值差为 $O_\gamma(m^{-2})$。沿射线由凸性不下降。若更远，支撑半平面给整段距离有固定宏观余量，取 $\gamma$ 足够小即可。相同的余量比较也允许把参考格点换为实际点。

每个方向的终点是同一平移，重数有界。在第 $j$ 步处，离连续孔至少为 $j/2$ 减一个固定常数，按物理长度计。经验孔与连续孔物理 Hausdorff 距离为 $O(1)$。一条给定边可被使用的步号数因此至多 $C r_{ij}$，每一步号重数有界。沿两方向望远镜求和，实际投影按 $A_s$ 计，方向误差至多 $Cm$ 乘 (1) 第二式。这给所取短排点的结论。长排在 $a_i\ge\gamma/3$ 时，用相邻短排上的两点及两条斜步即可，它们离孔余量满足刚用的较宽条件。每个格位只被最后这步用有界次。$\square$

## 2. 给短排两倍权

在 $t\le\gamma$ 令 $\theta(t)=0$，在 $t\ge2\gamma$ 令 $\theta(t)=1$，之间作光滑非减过渡，$|\theta'|\le C/\gamma$。写
$$
         P(X)=u(X)\theta(u(X)/\ell),\qquad
               \psi(t)=\theta(t)+t\theta'(t).
$$
给各参考格邻系数 $b_{ij}$ 如下。

| 行 | $b_{ij}$ |
|---|---:|
| 长排横边 | $0$ |
| 短排横边 | $2$，在最靠水平墙的首排或末排为 $1$ |
| 斜边有站点在参考竖墙上 | $3$ |
| 其他斜边 | $1$ |

给竖墙标记 $b_w=3$，角点取 $3/2$。水平墙标记一般取 $2\alpha$，在长排的真角点取 $3\alpha$，在短排首、末点取 $4\alpha$。置
$$
           p_{ij}=\tfrac23 b_{ij}P((Q_i+Q_j)/2),\qquad
                              p_w=\tfrac23 b_w P(Q_i).
$$

**定理 3。** 对任意实际速度，
$$
        \boxed{\quad
   \sum_{\mathcal S} p_{ij}D_{ij}
            +\sum_w p_w(-\nu_w\cdot v_i)
            =-\sum_i\psi(a_i)F_i\cdot v_i+o_\gamma(1)N_* .
        \quad}                                                     \tag{4}
$$
误差指绝对值上界。不使用被删边的投影速度。$p_{ij}\le C r_{ij}$，$p_w\asymp m$，在 $a_i,a_j\ge 3\gamma$ 的 $\mathcal S$ 上 $p_{ij}\ge c r_{ij}$。

**证明。** 先在参考方向计算。记 $d^0_{ij}=Q_j-Q_i$。每个参考星包括按墙自然截断的星都有
$$
               \sum_j b_{ij}d^0_{ij}=-\sum_{w\text{ 在 }i} b_w\nu_w .
$$
例如左墙长排端点每个邻排隙只有一条斜边，水平向内分量 $3/2$。短排左端每个邻排隙有水平分量 $-3/2+1/2=-1$，抵消短排的水平权。对水平墙首排只计一隙。离墙两格以上的内点有
$$
     \tfrac12\sum_j b_{ij}d^0_{ij}(d^0_{ij})^{\mathsf T}
           =\tfrac32 I+\sigma_i e_x e_x^{\mathsf T},\qquad
     \sigma_i=\begin{cases}-1&\text{长排},\\1&\text{短排}.\end{cases}
$$
后一项一般不为零，不能只验常系数的平衡。

在固定 $\gamma$ 下，$P$ 在参考站点的固定邻域内可用斜率 $\psi(a_i)F_i$ 作一阶展开，位移有界时误差 $o_\gamma(1)$。这是由 AdaptiveBand (2) 的一致梯度近似及连续梯度等度连续性，沿段积分，允许经验势的不可微点。中点公式与星的零阶相消给出 (4) 的参考方向版，余下一项为
$$
          -\tfrac23\sum_i \sigma_i h_i v_{ix},\qquad
                            h_i=\psi(a_i) F_{ix},                 \tag{5}
$$
另有 $o_\gamma(1)V$ 和墙带 $O(1)\sum_{\operatorname{dist}(X_i,\partial Q)\le4}|v_i|$。墙带项由 (1) 至多 $O_\gamma(m^{-1/2})N_*$。$h_i$ 有界，格邻之差为 $o_\gamma(1)$。

将相邻一长一短两排配对。只须比较远离竖墙的长排站点与邻排中左、右两个邻点。写 $v_i=(u_i^v,w_i^v)$，两邻点记为 $-,+$，设它们在上一排。由两投影的差，
$$
 u_i^v=\tfrac12(u_-^v+u_+^v)+\alpha(w_+^v-w_-^v)
                          +O(|D_{i-}^0|+|D_{i+}^0|).
$$
在下一排时第二项变号。乘 $h_i$ 求和，首项给短排的水平速度与其 $h$ 的配对，误差为 $o_\gamma(1)V$。第二项沿短排分部求和，只剩相邻 $h$ 差和墙端项。所用斜步投影差绝对和为 $O_\gamma(N_*/m)$，由 (1) 及 $A_s$。墙端和至多一条未配排均只有 $O(m)$ 项，费用由 (1) 为 $o_\gamma(1)N_*$。在内截断处按零延拓 $h$，非零项有整片缓冲。这样消去了 (5)。最后由 (1) 第二式，全部投影改回实际方向的费用为 $o_\gamma(1)N_*$。$\square$

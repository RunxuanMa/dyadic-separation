# 从一次压力变化检验跨支的得分差

对 [WallMemory](WallMemory.md) 的第一份荷载取真实平衡，让它只在**中心**随正则解求导，第二个构型保持不动。由此可把 [InversePressure](InversePressure.md) 的反压力导数 $T$ 用在与中心相距有限得分的位置，无须假设两个位置之间的任何接触保持。付出的费用是中心荷载的变化和目标点集上旧接触的松开量。下文给出不计折点的损失上界及其用于第一深窗的量词。

## 1. 控制得分 Hessian 的有限余量

用物理坐标。任取非共线点集 $X$ 与另一有标号点集 $Y$，各自间距至少一，直径都至多 $D$。记 $u=Y-X$，
$$
 \begin{split}
 f&=\nabla S(X)/n^2,\quad H_X=D^2 S(X)/n^2,\qquad
 R_X(u)=(S(Y)-S(X))/n^2-f\cdot u ,\\
 L&=\max_i\sum_{j\ne i}|X_i-X_j|^{-1},\qquad
 \Lambda=\lambda_{\min}\left(\sum_i (X_i-\bar X)(X_i-\bar X)^t\right),\\
 K&=\max(1,2LD^3/\Lambda).
 \end{split}
$$
此处 $K$ 是估计常数。$P_e$ 是投到垂直于 $\Delta_e X$ 的直线的正交投影，$\Delta_e$ 为点对差。

**引理 1**　任意两个这样的点集满足
$$
           H_X[u,u]\le 2K R_X(u).                                \tag{1}
$$
在 $n\asymp m^2,\ D=O(m)$ 时，可一致取 $K=O(1)$。若还知减去某一平移后 $\max_i|u_i|\le\delta=o(m)$，则可取 $K=1+o(1)$。后一条件非必需。

**证明。** 令 $v$ 是 $u$ 扣除最佳平移和标量倍 $X$ 后的最小二乘余量，于是 $\sum v_i=0,\ \sum v_i\cdot X_i=0$，全部 $P_e\Delta_e u$ 不变。以 $A,W$ 表示分别以 $X_i-\bar X$ 和 $Jv_i$ 为行的矩阵，$J$ 为直角旋转。$A^t W$ 对称，因为两个非对角元之差为 $\pm\sum X_i\cdot v_i=0$。将 $Q_{ij}=(X_i-X_j)\cdot J(v_i-v_j)$ 的行和列分别减去均值，得到 $-AW^t-WA^t$。故
$$
 \begin{split}
  2D^2\sum_{i<j}|P_{ij}\Delta_{ij} u|^2
     &\ge\|Q\|_F^2\ge\|AW^t+WA^t\|_F^2\\
     &=2\operatorname{tr}(A^t A W^t W)+2\operatorname{tr}((A^t W)^2)
          \ge 2\Lambda\sum_i|v_i|^2 .
 \end{split}
$$
由逐对余量下界及 Hessian 公式，
$$
 \begin{split}
 2n^2 R_X(u)&\ge\sum_{e}|P_e\Delta_e u|^2/|\Delta_eY|
                           \ge(\Lambda/D^3)\sum_i|v_i|^2,\\
 n^2 H_X[u,u]&=\sum_{e}|P_e\Delta_e v|^2/|\Delta_eX|
                                  \le 2 L\sum_i|v_i|^2 .
 \end{split}                                                       \tag{2}
$$
两处均求和于所有无序点对。第一式即使长短边互换、两方向相反也成立。半径 $j$ 至 $j+1$ 的环带内有 $O(j+1)$ 点，由不交半径 $1/2$ 圆盘可知，故 $L=O(m)$。任一过重心、半宽 $\epsilon m$ 的带中至多 $O(\epsilon m^2+m)$ 点，取足够小的固定 $\epsilon$ 得 $\Lambda\gtrsim nm^2$。

最后若 $\delta=o(m)$，对 $|\Delta X|\ge r$ 的项可直接用 $|\Delta Y|\le (1+2\delta/r)|\Delta X|$。其余项只在 (2) 第二式中用环带估计 $O(1+r)$ 代替 $L$，再用 (2) 第一式。取 $r=\sqrt{m(1+\delta)}$ 即得。$\square$

特别地，[WallMemory (2)](WallMemory.md) 的第二项可换成 $\kappa H_X/K$。还可在两种正半定型之间取凸组合。引理不声称任何有标号的两份最优者都能以 $o(m)$ 位移配对。

## 2. 压力变化与旧接触的松开

沿用 [ScoreScales §1](ScoreScales.md) 的 $I=(u_0,v_0),\ h=v_0-u_0$，$z=-S/(mn),\ a=z(u_0+),\ b=z(v_0)$，及 $e(y),\mathcal R$。$\ell=m-g^2 E/2,\ \lambda=ng^2/(2m)$。在正则得分 $y$ 取任一真实最优者 $X$ 和一组实际非负平衡 $l,b_w$。以右、上墙反力之和 $B$ 归一，记
$$
   \pi=l/B,\quad \beta_w=b_w/B,\quad
   s=e'(y)=(\lambda B)^{-1},\quad \kappa=1/B=\lambda s .
$$
点表示对 $y$ 的导数，$T=\dot s$。非接触、未用行的系数为零。写 $\mathcal E_\pi$ 如 [WallMemory (1)](WallMemory.md)。于是
$$
 \begin{split}
 \kappa f\cdot w+\mathcal E_\pi(X,w)&=\langle\beta,w\rangle,\\
         T&=\frac2{g^2}\big(\mathcal E_\pi(\dot X,\dot X)
                                   +\kappa H_X[\dot X,\dot X]\big)\ge0 .
 \end{split}                                                       \tag{3}
$$
第二式见 [InversePressure (1)–(2)](InversePressure.md)。

以下可在不影响长度的有限细分后，对每一最优者和每一实际平衡取局部解析延拓。事实上，论文 II 给出最优者的有限解析分段及固定的接触行。再对每个正支撑子集，细分使归一平衡方程的系数矩阵及增广矩阵秩分别不变。若在中心有解，则在邻域内相容。由固定非奇异子式解出主元，其他变量保持中心值，缩小邻域即保正。也可在中心任取支撑内满足求导方程的导数，用相应的一次函数延拓自由变量即可。全部选择都只需半代数条件。

任取闭窗中的 $E_Y$ 和该处一个可行点集 $Y$，无需最优。仍记 $u=Y-X$，令
$$
 \begin{split}
 t&=E_Y-e(y),\qquad d_Y=-S(Y)/(mn)-y,\\
 J_Y&=\frac{2}{g^2}\left(\sum_e\pi_e\frac{|\Delta_eY|^2-1}{2}
                             +\sum_w\beta_w g_w(Y)\right)\ge0,\\
 A_Y&=t+J_Y-s d_Y .
 \end{split}
$$
$g_w(Y)$ 用 $Y$ 自身的物理边长计算。$J_Y$ 只是旧行的松开量。$\dot J_Y$ 固定 $Y,E_Y$，只将 $\pi,\beta$ 换为其导数。

**定理 2**　对上述任意选择都有
$$
 \begin{split}
 g^2 A_Y={}&\mathcal E_\pi(u,u)+2\kappa R_X(u)\ge0,\\
 g^2(\dot J_Y-Td_Y)={}&\mathcal E_{\dot\pi}(u,u)+2\lambda T R_X(u)\\
     &-2\big(\mathcal E_\pi(u,\dot X)+\kappa H_X[u,\dot X]\big).
 \end{split}                                                       \tag{4}
$$
选 $K$ 使 (1) 成立。定义 $M\ge0$ 为使
$$
 -\mathcal E_{\dot\pi}(w,w)\le
   M\mathcal E_\pi(w,w)+\frac{\lambda T+M\kappa}{K}H_X[w,w]
                   \qquad\text{对所有 }w                           \tag{5}
$$
成立的任一数。可用 $\max_{\pi_e>0}(-\dot\pi_e/\pi_e)_+$，也可解广义特征值问题取最小值。空最大值作零。则有
$$
          Td_Y\le\dot J_Y+M A_Y+\sqrt{2K T A_Y}.                  \tag{6}
$$

**证明。** 第一式是 (3) 以 $w=u$ 测试再展开间隙，保留全部凸性余量。求导时 $\dot t=-s,\ \dot d_Y=-1,\ \dot R_X(u)=-H_X[u,\dot X]$，给出第二式。由 (5) 及 (1)，
$$
       -\mathcal E_{\dot\pi}(u,u)-2\lambda T R_X(u)\le M g^2 A_Y .
$$
交叉项用 $\mathcal E_\pi+\kappa H_X$ 的 Cauchy 不等式，(3) 给一个因子的平方为 $g^2 T/2$，另一个至多 $K g^2 A_Y$。即得 (6)。$\square$

## 3. 不乘折点数的积分

给定 $0<d\le b-y$，取 $Y_+$ 满足
$$
     E_+\le e(y+d),\qquad d_{Y_+}\ge d .
$$
可取右方的真实最优者，若 $y+d$ 在跳过的得分内，可用跳点的右迹，在 $b$ 可用闭值。允许任意重标号。对 $q>M$ 置
$$
 W_+=\frac{Td-KT/(2(q-M))-\dot J_+}{q}-J_+ .
$$
则
$$
       e(y+d)-e(y)-s d\ \ge\ W_+.                                \tag{7}
$$
确实，在 (6) 中用 $\sqrt{2KTA_+}\le(q-M)A_++KT/(2(q-M))$。由 $s\ge0$ 即得。未取绝对值的 $\dot J_+$ 保留了荷载下降的效应。

特别地，记 $N=(\dot J_+)_+/J_+$，分母为零时取零（此时 $\dot J_+=0$）。取 $q=M+N+K/d$，有
$$
 \begin{split}
 W_+&\ge \frac{Td^2}{2((M+N)d+K)}-2J_+,\\
 e(y+d)-e(y)+J_+&\ge \frac{Td^2}{2((M+N)d+K)} .                 \tag{8}
 \end{split}
$$
第二式直接由 $Td/2\le N J_++(M+K/d)A_+$ 得到，因为 $A_+,J_+\le e(y+d)-e(y)+J_+$。若全部原受力行保留，则 $N=J_+=0$。此时 (7) 比第二式多保留 $s d$。

若还有 $d\le y-a$，可另取 $Y_-$ 满足 $E_-\le e(y-d),\ d_{Y_-}\ge-d$，在跳幅内的选法同上。由 (4) 第一式，
$$
    e(y+d)+e(y-d)-2e(y)\ge W_+-J_- .                            \tag{9}
$$
两边的目标构型可以各自标号。

**定理 3**　置
$$
 \mathcal U(y,d)=\sup\left[\frac{Td}{2((M+N)d+K)}-\frac{J_+}{d}\right]_+,
 \quad
 \mathcal V(y,d)=\sup\left[\frac{W_+-J_-}{2d}\right]_+ .
$$
分别对上述允许的数据取上确界。固定 $K$ 可用引理 1 的显式常数，或只要求 $K\ge1$ 且在实际 $u_+$ 上验证 (1)。正则像集以外或尺度不可用时相应函数置零。则对 $d>0,\eta>0,d_0>0$，
$$
 \begin{split}
   \int \mathcal U(y,d)\,dy&\le h,\\
   |\{y:\sup_{d>0}\mathcal U(y,d)>\eta\}|&\le h/\eta,\\
   \left|\left\{y:\sum_{j\in\mathbb Z}
              \mathcal V(y,2^jd_0)^2>\eta^2\right\}\right|
                                                  &\le80h/\eta .
 \end{split}                                                       \tag{10}
$$
前两式还允许在 $\mathcal U$ 中一并取 $[s+W_+/d]_+$ 的上确界。

**证明。** 全部检验在有限分割后可用半代数条件，平方和用有限和取极限。第一式将 (7)–(8) 与 $[e(y+d)-e(y)]/d$ 比较，用 $e$ 的常数延拓和 $\int e'=h$。第二式再用 [ScoreScales (9)](ScoreScales.md) 后的单侧最大函数估计。由 (9)，$\mathcal V$ 受该文 (9) 右边除以 $g$ 控制，用同一列核的平方函数弱型估计即得第三式。$\square$

对 (10) 任一例外集 $G$，设已得 $|G|\le B_*$。它至多承担 $mB_*/\ell(v_0)$ 归一化连续损失。任取 $L_0\subset[a,b]$ 为得分区间，则
$$
      \frac{H_I}n\ge\frac m{\ell(u_0)}
       [\,|L_0|-|L_0\cap(\mathcal R\setminus G)|-B_*\,]_+.         \tag{11}
$$
这是 [ScoreScales (2)–(3)](ScoreScales.md) 的换元。式中 $H_I$ 只计 $u_0<E<v_0$ 的真跳。上式要求另控未通过检验的正则得分，不能把它们当作跳幅。

## 4. 第一深窗

用 [FirstClean (1)](FirstClean.md) 中严格子窗及其适用点数，$h\le3m^{-r}$。固定 $0<\epsilon<r$，$\eta=m^{-r+\epsilon}$。除了至多 $3m^{-\epsilon}$ 个单位的正则物理得分外，**同时对每一真实最优者、每一组如上荷载及其局部导数、每个允许的右侧尺度及每一份允许的后构型**，都有
$$
       \frac{T}{M+N+K/d}\ \le\ 4\eta
     \qquad\text{或}\qquad
       J_+\ \ge\ \frac{Td^2}{4((M+N)d+K)} .                      \tag{12}
$$
这是 (10) 第二式的直接逆否命题。在 $[a,a+c]$ 取充分小的固定 $c>0$，则相应正则最优者全有 FirstClean 的外部标号，且除该文 (2) 所列的小量外具有高压。确实 $dz\ge(\ell/m)\,d\mathfrak l$ 连同跳幅对应式允许这样截取，边长项在整个子窗只贡献 $O(h/m)$。因此若前 $c$ 个物理得分单位没有任何跳幅，在其前半部可以固定 $d=c/2$，并只用带有外部标号的真实最优者作目标。在两份构型保留相同承力行时必须有
$$
                          T\le 4\eta(M+2K/c).
$$
即使在这两个得分之间最优支切换很多次也一样。

(12) 在 $T$ 小、归一荷载变化快或接触松开多时不能单独给出矛盾。尤其高压 $1/s$ 大本身不保证 $T$ 大。这里没有由第一层表门槛的不连续推断有限点数下的真跳。

[精确核验](../certificates/pressure_drift.py) 用 [WallMemory §3](WallMemory.md) 的五点局部例，先以拱高为变量从实际得分独立计算 $s,T$，再对保留承力行的标号及两种打乱标号验证 (3)–(4) 和交叉项。另用非等距点集核验 (2) 的双中心化。

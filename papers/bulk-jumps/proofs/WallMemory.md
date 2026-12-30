# 允许更换最优构型的两次荷载检验

由 [TerminalEnergy](TerminalEnergy.md) 的边界二次型可用接触图计算一个力的对偶范数。这里让它控制**有限得分差**。第一份荷载用来控制位移的平方和，第二份用来估计得分的线性项。两个点集无须位于同一最优支。即使没有自应力，也能用真实得分平衡做第一份荷载。

结果给出 [WindowSum](WindowSum.md) 的一个连续损失上界，不乘折点数。与 [ScoreScales](ScoreScales.md) 的中心二阶差相比，这里的单侧版本只用比中心得分低的一个点集。末节给出必须保留的例外。

## 1. 任意两个物理点集

$\ell(E)=m-g^2 E/2$。在 $X,Y$ 两个有标号点集上取 $E_X\le E_Y$，各自满足物理正方形和间距一约束。写
$$
 t=E_Y-E_X,\quad u=Y-X,\quad
 D=\frac{S(X)-S(Y)}{mn}\ge d>0,\qquad f=\nabla S(X)/n^2 .
$$
定向边 $ij$ 的差记为 $\Delta_e$，墙 $w$ 的外法向为 $\nu_w$，其外侧值 $c_w(\ell)$ 在右、上为 $\ell$，其余为零。允许用**任意点对**和点墙关联。写
$$
 \begin{split}
 \mathcal E_l(u,v)&=\sum_e l_e\Delta_eu\cdot\Delta_e v,\qquad
    \langle b,v\rangle=\sum_w b_w\nu_w\cdot v_{i(w)},\\
 B_b&=\sum_{\rm 右、上}b_w,\qquad
 g_w(X)=c_w(\ell(E_X))-\nu_w\cdot X_{i(w)},\\
 G_{l,b}&=\tfrac12\big(\mathcal E_l(Y,Y)-\mathcal E_l(X,X)\big)
                           +\sum_w b_w\big(g_w(Y)-g_w(X)\big).
 \end{split}                                                      \tag{1}
$$
特别注意 $G$ 为有符号量。用在 $X$ 活跃的行且荷载非负时，$G\ge0$。用在 $Y$ 活跃的行且荷载非负时，$G\le0$。两端都活跃则为零。

第一组用 $\pi_e\ge0,b_w$，$B_b=1$，以及体力系数 $\kappa\ge0$。墙系数允许有符号。第二组用 $l_e\ge0,b'_w$，不要求归一。定义两个未平衡的线性泛函
$$
 \begin{split}
 p(v)&=\kappa f\cdot v+\mathcal E_\pi(X,v)-\langle b,v\rangle,\\
 r(v)&= f\cdot v+\mathcal E_l(X,v)-\langle b',v\rangle .
 \end{split}
$$
取 $M\ge\sqrt 2\ell(E_X)$，$P_e^\perp$ 为垂直于 $\Delta_eX$ 的正交投影，置
$$
 \begin{split}
 A(v)&=\mathcal E_\pi(v,v)+
            \frac{\kappa}{Mn^2}\sum_{\text{全部点对}}|P_e^\perp\Delta_e v|^2,\\
 \|p\|_*&=\sup\{p(v):A(v)\le1\},\qquad
 \|r\|_*=\sup\{r(v):A(v)\le1\}.
 \end{split}                                                      \tag{2}
$$
只使用这两个范数都有限的检验。它们由一个半正定矩阵的广义逆给出，泛函不消去核时为无穷。删去 (2) 中第二项得到较大的对偶范数，同样可用，此时只要求解标量网络问题。设
$$
 \begin{gathered}
 \lambda=\frac{ng^2}{2m},\quad P=(\lambda B_{b'})_+,\quad
 \alpha=\|p\|_*/g,\quad R=(ng/m)^2\|r\|_*^2,\\
 J=\frac2{g^2}G_{\pi,b},\qquad J'=\frac nm G_{l,b'},\qquad
                           \rho=\kappa/\lambda .
 \end{gathered}
$$
这里的 $\alpha$ 是残差量，和格排距无关。

**定理 1**　对任一检验都有
$$
 \boxed{\quad
 d\le P t+J'+\sqrt R\left(\alpha+
             \sqrt{\alpha^2+t+J-\rho d}\right).
 \quad}                                                            \tag{3}
$$
根号内必非负。可取第一组为 $X$ 的任一非零非负自应力（$\kappa=0$），也可把任一真实得分平衡同时除以它的 $B$，取 $\kappa=1/B$。两种情形都有 $\alpha=0$，后一种 $\rho=1/(\lambda B)$。正则全局最优者时这就是反压力 $1/U$。两种都没有给后一个点集强加任何平衡条件。

**证明。** 设 $D_0=mD/n$，用物理分数除以 $n^2$。凸性余量满足
$$
    -f\cdot u-D_0
            \ge \frac1{2Mn^2}\sum_e|P_e^\perp \Delta_e u|^2 .
$$
逐对用 $|a|-\widehat b\cdot a\ge |P_b^\perp a|^2/(2|a|)$，$a=\Delta_eY,b=\Delta_eX$，不要求两向投影为正。另一方面
$$
 G_{\pi,b}=
       \mathcal E_\pi(X,u)+\tfrac12\mathcal E_\pi(u,u)
                       -g^2t/2-\langle b,u\rangle .
$$
所以 $\tfrac12 A(u)+\kappa D_0\le g^2t/2+G_{\pi,b}-p(u)$。令 $s=\sqrt{A(u)}/g$，有
$$
               s^2-2\alpha s\le t+J-\rho D .
$$
第二组只保留得分凸性及 $\mathcal E_l(u,u)\ge0$，以同一展开得
$$
                    D\le P t+J'+\sqrt R\,s .
$$
两式代入并使用 $D\ge d$ 即得。$\square$

特别地，若 $\pi,b$ 是归一实际平衡，在两个位置都保留其行，且 $\rho d=t$，则 $s=0$。在非共线且至少一条正接触的情形，(2) 的核只有平移。确实使全部点对的垂直项为零的速度是位似加平移，再用一条正接触即可。因此此时 $d>0$ 不可能。若选第一组为纯自应力，(3) 是 [FrozenStress (7)](FrozenStress.md) 的一次对偶范数写法。实际平衡保留了 $-\rho d$ 及得分的横向二次项。

### 计算残差的两个方法

第一组取自实际平衡时，第二组可取另一份未归一实际平衡，再从其中撤出若干接触或墙行。$r$ 仅由撤出的那些行给出，$P$ 及 $J'$ 则只看保留行。也允许第二组直接重新配重。

若 $r(v)=\sum_e z_e\cdot\Delta_e v$，只使用正 $\pi_e$ 边，则
$$
           R\le (ng/m)^2\sum_e |z_e|^2/\pi_e .
$$
最小右边给删去 (2) 第二项后的精确值。沿路径输送一个力再叠加也可用这个估计。分量上不满足合力为零时不能把相应的费用取零。保留 (2) 第二项时还可以把余力送到全部点对的横向上，权重为 $\kappa/(Mn^2)$，也可直接解 (2)。

## 2. 不计折点的连续损失上界

在 [ScoreScales §1](ScoreScales.md) 的开窗 $I=(u_0,v_0)$，用宽 $h=v_0-u_0$、损失坐标 $z=-\ell F_n/(mn)$、$a=z(u_0+),b=z(v_0)$、连续非减的反函数 $e(y)$、正则像集 $\mathcal R$。反函数在窗内真跳所略过的得分段上取常值，向 $[a,b]$ 外作常数延拓。固定 $0\le\theta<1,\ N>0$。

称 $y\in\mathcal R$ 通过检验，若能在 $E_X=e(y)$ 选到一个真实全局最优者 $X$，另选 $0<d\le b-y$，以及某个
$$
        e(y)\le E_Y\le e(y+d),\qquad -S(Y)/(mn)\ge y+d
$$
处的可行 $Y$，在第 1 节的任一组数据上同时满足
$$
 \begin{split}
 P+R/d&\le N,\\
 J'+\sqrt R\left(\alpha+
           \sqrt{(\alpha^2+J-\rho d)_+}\right)&\le\theta d .
 \end{split}                                                       \tag{4}
$$
$Y$ 可重新标号。总可在 $e(y+d)$ 取一份达到损失至少 $y+d$ 的点集，在跳幅内部用右侧极限，在开窗右端可用闭值。是否存在费用足够低的一份是另一回事。记通过者的集合为 $\mathcal C_N$，固定网格时可测，由半代数选择可见。

**定理 2**　令 $c_\theta=((\sqrt{5-4\theta}-1)/2)^2$，则
$$
      |\mathcal C_N|\le N h/c_\theta,\qquad
      \int_{\{E:\ z(E)\in\mathcal C_N\}}\!
                   \frac{-F'_n(t_m(E))}n\,t_m'(E)\,dE
            \le\frac m{\ell(v_0)}\,\frac{N h}{c_\theta}.           \tag{5}
$$
积分仅在开窗正则部分。对任一损失区间 $L\subset[a,b]$，有
$$
 \frac1n\sum_{E\in I}
     [F_n(t_m(E))-F_n(t_m(E)+)]\ \ge\
   \frac m{\ell(u_0)}
       [\,|L|-|L\cap(\mathcal R\setminus\mathcal C_N)|-N h/c_\theta\,]_+ .
                                                                    \tag{6}
$$

**证明。** (3) 和 (4) 给 $(1-\theta)d\le Pt+\sqrt{Rt}$。因此 $Nt/d\ge c_\theta$，且
$$
                    e(y+d)-e(y)\ge c_\theta d/N .
$$
此处 $d$ 允许逐点任意挑选。对 $0<\eta<c_\theta/N$，用函数 $e(y)-\eta y$ 的未来上确界，严格小于该上确界的开区间的端点取相同函数值，故这些区间长度和至多为 $h/\eta$。换言之，由单侧最大函数弱型估计即得，具体见 ScoreScales (9) 后的证明。令 $\eta\uparrow c_\theta/N$。其余用该文 (2)–(3) 将真实跳幅、连续积分及物理边长改变量分开。$\square$

### 三个用法

* 在 [FirstClean (1)](FirstClean.md) 的严格开子窗，$h\le3m^{-r_{\rm win}}$。取 $N=m^{r_{\rm win}-\epsilon}$，$\theta$ 固定，则通过者只能承担 $O_\theta(m^{-\epsilon})$ 归一化连续损失。若前一个固定正量 $z_*$ 没有跳幅，则在其前半中除 $O_\theta(m^{-\epsilon})$ 个得分单位外，**每一个**最优者与**每一个**较低得分的允许目标都要违反 (4)。可固定取 $d=z_*/3$，这里 $z_*$ 按物理损失坐标读，在该子窗内可取任意充分小固定常数。
* 令第一组为真实平衡，取某个小的 $P$ 预算。对于上述未通过的中心，凡 $R\le d(N-P)$ 且 $J'\le\theta d/2$，必须有 $R>0$ 和
$$
             J>\rho d+\frac{\theta^2 d^2}{4R}
               \qquad (0<\theta<1).                              \tag{7}
$$
因此即使正则斜率很高，只要存在低费用的第二组，就能给**第一组受力行**在后一个点集的松开量下界。这一结论可以只在第一组的部分行上检查第二组。若两组的行都能在 $Y$ 中保持，$J=J'=0$，则直接要求 $P+R/d>N$。
* 还可以令两组非负荷载均放在 $Y$ 的活跃行上。此时两项 $J,J'$ 都非正，(4) 第二行只须 $2\alpha\sqrt R\le\theta d$。这时必须在 $X$ 的位置计算两份未平衡力，不能认为 $Y$ 处的平衡在 $X$ 也成立。

## 3. 多次接触切换时的覆盖

不要求图一直保留。设开窗中的一组正则点有如下性质，每个点能选一份最优者，分成至多 $k$ 类。对同一类中任何先后两个所选点，取 $d=D$，能让 (3) 中
$$
 P\le P_0,\qquad R\le R_0,\qquad
 J'+\sqrt R\left(\alpha+
           \sqrt{(\alpha^2+J-\rho D)_+}\right)\le A_0 .
$$
这里 $A_0\ge0$。则这组点的物理损失像可用 $k$ 个区间覆盖，每个长度至多
$$
                      A_0+P_0 h+\sqrt{R_0 h}.                    \tag{8}
$$
只在同类点之间用 (3)，取该类像的上下确界即可。特别是取第一组为实际平衡，要求同类两点间能保持两组正荷载行，就可取 $A_0=0$。两点之间经过的其他图、其他得分和其他分支均无须相同。也可用 $X$ 的真实得分和墙力在第二组作重新配重，仅保持所选行。这里 $k$ 是满足这些**配对和费用条件**的类数上界，不能用候选图数解释为真跳数。

**限度。** (5) 是一个无需折点数的上界，(8) 在给出覆盖时还可与 [论文 VI](../../paths/ScoreSteps.md) 的值域间隙方法结合。没有证明真实最优者都能通过 (4) 或用足够少的类达到 (8)。即使没有跳，接触的更换也可能使 $J$ 很大，或使校正体力的 $R$ 很大。特别地，到窗端的真跳没有进入 (6)。

### 一次平方根开启的常数

检验 (3) 中平方根项的系数。用 [TransverseFlow §4](TransverseFlow.md) 的局部例，$n=5,m=2,g=1$，四个角和点 $(\ell/2,H)$，$H=\sqrt{1-\ell^2/4}$，$\ell=2-E/2$。对充分小的 $E>0$ 只有两条点对接触，即第五点到两下角的边。第五点的力为 $(0,-F)$，$F\to F_* =4/(25\sqrt5)>0$。两边实际荷载 $p=F/(2H)$，其余反力由角点平衡确定，$B=p\ell/2+O(1)$。第一组取归一实际平衡，$\pi_e=p/B\to1$。第二组取 $l=0$，墙力为各角点自身的 $f$ 加上在两个下角各分配一半的第五点体力，均用角点的两条外法向表示。于是 $P=O(1)$，
$$
       r(v)=(0,-F)\cdot(v_5-(v_1+v_2)/2)
$$
其中 $1,2$ 是下角，故可用 $R\le(5/2)^2 F^2/(2\pi_e)$。任取 $0<E_X=o(E_Y)$，令 $E_Y\to0$，均在这条支上。$J=J'=0$。直接展开两条通向上角的距离，得
$$
            \frac{D}{\sqrt{E_Y-E_X}}\longrightarrow
                           \frac{5 F_*}{2\sqrt2}.
$$
这恰是 (3) 取 $d=D$ 后用上述费用上界及略去 $-\rho D$ 所给的极限。例子检验有限构型不等式的系数，不声称这些点达到全局最大。

[精确核验](../certificates/wall_memory.py) 以两组角点间距检验上述两次加载及保留 $-\rho D$ 的根号，还核对有符号的非接触间隙。

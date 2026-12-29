# 用得分损失作自变量的接触转动上界

[ContactRotation §2](../../square/ContactRotation.md) 的二阶恒等式在正则段上给出非负曲率。本篇在**真实全局得分**的损失坐标中积分。越过换支时只计反压力的下降，允许右导数为负无穷。窗口两端可能很大的竖直跳幅和压力变化都不计入。

## 1. 同一个全局反压力

给定 $m>0,\ g>0$ 和开区间 $I=(u,v)$，令
$$
 \ell=m-Eg^2/2>0,\quad t=1/\ell,\quad h=v-u,\quad
 D(E)=(\mathcal B_n(m)-F_n(t))/n .
$$
要求 $t([u,v])$ 在可行区间内部，$n\ge 3$，$\mathcal B_n(m)$ 也可换成任意常数。实际点为 $X_i\in[0,\ell]^2$，令 $S(X)=\sum_{i<j}|X_i-X_j|$。置
$$
 z(E)=-\frac{\ell F_n(t)}{mn}=-\frac{S(X)}{mn},\qquad
 \lambda=\frac{ng^2}{2m} .
$$
第二个等号用于最优者。$z$ 严格增加。只在各正则开段内按 $z$ 求导，$\dot X=dX/dz$。用 [IntegerPaths](IntegerPaths.md) 的非负平衡，$f_i=\nabla_i S(X)/n^2$，$l_e$ 为单位接触上的轴向力，$B=B_x+B_y$ 为右墙和上墙反力和，不加其他力。定义
$$
 \begin{split}
 U&=z'_E=\lambda B,\qquad s=1/U,\\
 T&=\frac{2}{g^2 B}
     \left(\sum_{e=ij} l_e |\dot X_j-\dot X_i|^2
                       +\frac{D^2 S(X)[\dot X,\dot X]}{n^2}\right),
      \qquad T_c=\frac{2}{g^2 B}\sum_{e=ij} l_e |\dot X_j-\dot X_i|^2 .
 \end{split}                                                       \tag{1}
$$
$D^2 S$ 只表示得分 Hessian。接触项中的模恰为单位接触转角对 $z$ 的导数绝对值。**$U,s,T$ 与最优者、受力选择无关**，且
$$
              \boxed{\qquad \frac{ds}{dz}=T\ge T_c\ge0 .\qquad}   \tag{2}
$$
对固定最优解析支，$T_c$ 也不依赖受力选择。以下对正则集的 $dz$ 积分约定为 $U\,dE$，不包括任何跳幅。$T_c$ 可取任一选择，或每个正则点对全部选择取上确界。有限解析分割和半代数性保证可测。

**核查。** 由 [论文 II](../../polytopes/SeparationPolytopes.tex) 选取有限解析分割，保留所有真实最优分支并固定接触及贴墙条件。以 $X'_E$ 测试平衡，接触边贡献为零，左下墙速度法向分量为零，右上墙法向分量都是 $-g^2/2$。故 $z'_E=\lambda B$。又
$$
    B=p+F_n(t)/n^2,\quad p=-tF'_n(t)/n^2\ge0,\qquad
       U=\frac{\ell}m D'_E+\lambda F_n(t)/n^2>0 .                \tag{3}
$$
由接触等式，$\Delta X\cdot\Delta X''_{EE}=-|\Delta X'_E|^2$。墙法向加速度为零。因此
$$
 -\frac{g^2}{2} B'_E
    =\frac1{n^2}\frac{d^2}{dE^2}S(X)
    =\sum l_e|\Delta X'_E|^2+
                        \frac1{n^2}D^2 S(X)[X'_E,X'_E].
$$
没有对所选乘子求导。把右边的速度换成 $U\dot X$，用 $ds/dz=-\lambda B'_E/U^3$ 得 (2)。凸性给出 Hessian 项的符号。正则段上的 $s$ 非减。端点单侧极限按 $1/\infty=0$ 处理，因 $S>0$ 及 (3)，每个固定网格上不会有 $s=\infty$。

## 2. 包含任意多次换支的积分

令 $\mathcal J$ 为 $I$ 内真跳位置，$\mathcal K$ 为 $I$ 内连续下折位置，按间距的原定义通过 $t(E)$ 拉回。记 $N=1+|\mathcal J|+|\mathcal K|$。给定 $r>0$，置
$$
 R(r)=\sum_{a\in\mathcal J\cup\mathcal K}
      \big(\min\{s(a-),r\}-\min\{s(a+),r\}\big)_+ .
$$

**定理 1**　对 $I$ 的任意正则可测部分 $G$，有
$$
 \begin{split}
   \int_{\{s<r\}} T\,dz &\le r+R(r),\qquad
                 \int_{\{s\ge r\}}dz\le h/r,                    \tag{4}\\
   a\,\Big(\int_G dz\Big)^2 &\le 2Nh
                           \qquad\text{若在 }G\text{ 上 } T\ge a>0 .       \tag{5}
 \end{split}
$$
在 (5) 中还可把 $2Nh$ 直接换成
$$
             2\left(\sum_\nu\sqrt{h_\nu}\right)^2 ,
$$
其中 $h_\nu$ 为按 $\mathcal J\cup\mathcal K$ 分段后各段的能量长度，可以只取与 $G$ 有正测交的段。若 $G$ 只用首若干单位损失，先将窗口截短到该处再算 $N,h_\nu$。在 $\{T\ge a\}$ 内的连续损失还有界
$$
 \boxed{\quad \int_{\{T\ge a\}}D'_E\,dE\le
    \sup_I\frac m\ell\,
     \min\left\{\sqrt{\frac{2Nh}a},\
            \inf_{r>0}\left(\frac{h}{r}+\frac{r+R(r)}{a}\right)\right\} .\quad}
                                                                    \tag{6}
$$

**证明。** 在 $F_n$ 连续的分点处，由 (3) 及 $t'_E>0$，仅当发生连续下折才会有 $s(a+)<s(a-)$。这里一侧导数等于相应正则导数的极限，由半代数性及单侧中值定理可知。对每个正则开段积分 $\min(s,r)$ 的导数，跨分点相加得到 (4) 第一式，包括 $s(a+)=0$ 的情形。另一式用 $s\,dz=dE$。

在两个相邻切口间，$z$ 取端点的内迹后连续且严格增加，$s$ 按 $z$ 非减。即使最优构型跨分支不连续，$s$ 也只能有非负变化。将 $G$ 在这段的像记为 $A$，其 Lebesgue 长度为 $b_\nu$。由 (2)，在此段任意正则坐标 $y$ 处，
$$
                    s(y)\ge a\,|A\cap(-\infty,y)| .
$$
对 $y\in A$ 积分，左边不超过 $h_\nu$，右边为 $a b_\nu^2/2$。各段相加并用 Cauchy 即得 (5) 及其加强。由 $D'_E\le(m/\ell)U$ 和 (4)–(5) 得 (6)。所有积分都可先在有限分段内部做，再取单侧极限。$\square$

例如连续下折很多但都在已有的高压上只作小幅加压时，$R(r)$ 可远小于 $r|\mathcal K|$。在一个正则段内只有接触转动而无压力回升，(5) 的因子 $2$ 对抽象方程 $s_z=a,\ s(0)=0$ 取等。此例是平方根开启的模型，未断言任意接触图都能取等。

## 3. 第一层的定量结果

取 [WindowSum](WindowSum.md) 定理 1 的窗，$0<\beta<1/2$，仍记宽为 $h$。开窗按
$$
 \frac{ F_n(t_m(u)+)-F_n(t_m(v))}{n}
   =\int_I D'_E\,dE+\mathcal H(I)/n,\qquad
 \mathcal H(I)=\sum_{a\in I}\big(F_n(t_m(a))-F_n(t_m(a)+)\big)       \tag{7}
$$
分解。若该窗无真跳，令 $k=|\mathcal K|$。则对任意 $a>0$，
$$
  \frac{\int_{\{T\ge a\}} D'_E\,dE}{\int_I D'_E\,dE}
    \le (1+o(1))\frac{\sqrt{2(k+1)h}}{\sqrt a\,m^{1/2-\beta}}.       \tag{8}
$$
所以若 $k+1=o(a m^{1-2\beta}/h)$，**绝大部分归一化得分损失处，所有真实最优分支上的 $T_c$ 都小于 $a$**。例如对 $k+1\le m^{1-3\beta}$ 可取 $a=m^{-\beta}$。在这些位置，对任何 $\eta>0$，
$$
       \sum_{e:\,|d\theta_e/dz|\ge\eta g} l_e
              \le \frac{a B}{2\eta^2}.                              \tag{9}
$$
左边是接触荷载和，归一化所用的是墙荷载 $B$，并非总接触荷载 $\ell p$。因此在与墙反力可比的任一组受力排上也有信息。

同理，在 [ThresholdMotion](ThresholdMotion.md) 的 $I_n$ 内，设没有真跳且 $k+1=o(m^{1/10+2\beta})$，则可取某个 $a=o(1)$ 使 (9) 在前 $\tfrac13m^\beta$ 个损失单位中除 $o(m^\beta)$ 外成立。对于**首个固定单位**，充分条件为 $k+1=o(m^{1/10})$，也可只计该单位内的折点。用 [ShiftWindow](ShiftWindow.md) 的更短平均宽度时，对任意 $0<\gamma<1/6$ 取该文指数 $\max(1/10,\gamma)<\gamma'<1/6$。除 $O(m^{2-(\gamma'-\gamma)/2})$ 个点数外，宽度至多 $m^{-(\gamma+\gamma')/2}$，故首单位的条件可取 $k+1\le m^\gamma$。这些推论都由 (6)、(7) 和两端的损失下界直接得到。

这给出一条检验。若窗口中能独立限制 $R(r)$ 或下折数，带有明显受力转角的部分就不足以承担全部损失。反之，需要排除的是大量压力回升，或压力极高而每个单位损失所需的受力转角很小的机制。[壁间力的横向分量](TransverseFlow.md) 给出后一情形的静态检验。本文没有证明下折数上界或 $T$ 的统一正下界。

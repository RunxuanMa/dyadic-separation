# 整锚排前方任意深度的尖锐加权堆积界

## 结论

物理坐标为 $(x,\alpha y)$，$\alpha=\sqrt3/2$，朝孔内为 $y$ 增大。横向周期 $L\ge5$ 是整数。半柱面上有一排给定的锚 $(i,0)$，$i\bmod L$。允许在 $y>0$ 任意加点，只要求整个集合（含锚及周期像）单位分离。记
$$
 f_h(y)=\min(1,(1+h-y)_+).
$$

**定理 1。** 对一切实数 $h,s\ge0$，
$$
 \begin{split}
 \sum_{y>0} f_h(y)&\le hL,\\
 \sum_{y>0}(s-y)_+&\le L\sum_{j=1}^\infty(s-j)_+ .                    \tag{1}
 \end{split}
$$
两式均由三角格逐参数取到，包括非整数参数。允许有限行，只需填到权的支撑外。这里没有指定新增点数。特别地，若新增 $aL+b$ 个点，$a,b$ 为整数，$a\ge0,\ 0\le b<L$，则
$$
                  \sum y\ \ge\ La(a+1)/2+b(a+1).
$$
取 $s=a+1$ 即得。先填满 $a$ 排，再在第 $a+1$ 排任选 $b$ 个格点可达。

还有定量余项。取 [MedianCut §3](MedianCut.md) 的饱和延拓和 Delaunay 三角化。$Y_T$ 为三角形最高点的 $y$，$e_T$ 为三边长度之和减三。两式右边可各自减去
$$
 \frac1{2000}\sum_{Y_T\le h} e_T,\qquad
 \frac1{2000}\sum_T (s-\lceil Y_T\rceil)_+ e_T .                   \tag{2}
$$
延拓增加的点的权也可以从上界中另扣。只在一个周期内求和。

下面给出计算机辅助证明。用到两份完整源文件 [median.cpp](../certificates/ramp/median.cpp)、[dyadic.hpp](../certificates/ramp/dyadic.hpp)。所有小数表示精确有理数。程序用整数外包实区间，没有以取样代替连续情形。这是平直孔边的结论。实际点数问题中，若要由此排除某一得分，还须处理不齐的锚、侧边、弯曲和真实势。

## 1. 三角形证书

[MedianCut §§3–4](MedianCut.md) 已给出中位高度计数及逐三角形的充分条件。在其式 (6) 的记号中，按高度排序，必要时反射横坐标，使连续两步的物理向量为 $(u,\alpha p),(v,\alpha q)$，$p,q\ge0$，$D=uq-vp>0$。第三条从最低到最高的边为 $(w,\alpha s)$，$w=u+v,\ s=p+q$。以下 $s$ 局部表示高度差。边号顺次为 $1,2,3$，边长 $r_i$，对角 $\gamma_i$。三角形只需满足边长至少一、外接半径至多一。所以
$$
 1\le r_i\le2,\quad \pi/6\le\gamma_i\le 2\pi/3,\quad
 1\le D\le4/\alpha.
$$
其中 $D$ 的下界看最大角及其两邻边即可。

给一条向上的边 $(U,\alpha a)$，记 $r$ 为长度，$x=U/r,\ y=a/r$。取以下函数
$$
\begin{split}
 P(a)&=.303-.933a^3+.040(1-8a)_+,\\
 \lambda(a,r)&=.389a^2+1.120(a-.5)_++(r-1)P(a),\\
 C&=\operatorname{sgn}(U)(1-a)_+\lambda(a,r),\\
 d(y)&=y|1-y^2|,\qquad R(y)=y^2(1-y^2)(1-3y^2),\\
 B_0(x,y)&=x(.579d(y)-.058R(y)+.439d(y)R(y)),\\
 K(r,y)&=.147|ry-1|+.158-.425(r-1)+.252(r-1)y-.084y,\\
 B&=B_0(x,y)+(r-1)U K(r,y),\\
 W(r,c)&=(r-1.4)_+(3.012c+.319\operatorname{clip}(c,-.3,.3)).
\end{split}                                                       \tag{3}
$$
$B,C$ 关于 $U$ 奇，$B(1,0)=0$。给每边加的无向修正为 $-W(r,\cos\gamma)\min(f_P,f_Q)$，此处 $P,Q$ 表端点。两侧相加非正，因为同边两对角和至多 $\pi$，而括号是自变量的奇单调函数。锚边修正为零。下记
$$
 A=B_1-W_1,\quad B'=B_2-B_3-W_2-W_3,\quad
 t=1+h-y_M .
$$
令 $l,f,b$ 分别为 $p+t,t,t-q$ 截入 $[0,1]$。所需证的局部余量为
$$
 \mathcal R(t)=u\min(q,t_+)-v\min(p,(p+t-1)_+)-f
    + C_1(l-f)+C_2(f-b)-C_3(l-b)+Af+B'b .                         \tag{4}
$$

**引理 2。** $\mathcal R(t)\ge0$，而 $t\ge 1+q$ 时 $\mathcal R(t)\ge .001e_T$。

由引理即得定理。确实，锚边有向值之和为 $L(1+2h)$，中位高度的权和为 $L+2\sum_{y>0} f_h(y)$，$t\ge1+q$ 正是 $Y_T\le h$。第二式在整数 $s$ 处把 $h=0,\ldots,s-1$ 的第一式相加，余项计重 $(s-\lceil Y_T\rceil)_+$。在逐个整数区间内用左端凸性、右端及余项仿射性。最后删去延拓的点。$\square$

下证引理。只需核验以下节点，编号与程序一致。
$$
 0:\ t=0,\qquad 1:\ t=1,\qquad 2:\ t=1-p,\qquad
 3:\ t=q,\qquad 4:\ t=1+q.
$$
还可能有节点 $-p$，其上及更左为零。节点 4 右边为常数。记 $F(z)=\sqrt{1-.75z^2}$。两条短纵步各有一个符号限制
$$
 p<1\Rightarrow u\ge F(p),\qquad q<1\Rightarrow -v\ge F(q).
$$
事实上 $\theta=\arg(u,\alpha p)$ 与 $\psi=\pi-\arg(v,\alpha q)$ 都非负，$\theta+\psi=\gamma_3\le2\pi/3$。$\sin\theta<\alpha$ 强迫 $\theta<\pi/3$，对 $\psi$ 同理。另外 $p\ge1$ 时 $v\le0$。否则 $\psi>\pi/2,\ \theta<\pi/6$，故 $r_1>\sqrt3$，而两步夹角锐，$r_3>2$。同理 $q\ge1$ 时 $u\ge0$。

## 2. 两个全域检验

节点 4 和 1 的余量顺次为
$$
 \begin{split}
 D-1+A+B',\\
 D-1+A+(1-z)(C_2-C_3)+zB'-u(q-1)_+,\qquad z=(1-q)_+ .
 \end{split}                                                      \tag{5}
$$
当 $q\ge1$ 时第二行即 $u-1-vp+A$。小 $p$ 时也可把第二行写成 $u-1-vp+A+z(B'-u)+(1-z)(C_2-C_3)$。

程序 Global 对这两式分别减去 $.001e_T$ 和零，验证下界零。以下是全参数覆盖及等号处使用的解析分支。令 $k$ 指向最小角，$d,\xi,z_0,o\in[0,1]$，
$$
 \gamma_k=(2-d)\pi/6,\quad
 \gamma_{k+1}=\gamma_k+d\xi\pi/2,\quad
 \gamma_{k+2}=\gamma_k+d(1-\xi)\pi/2,\quad
 r_k=1+z_0(2\sin\gamma_k-1).
$$
角标循环。由正弦定理给出其余两边，$\theta=o\gamma_3,\ \psi=(1-o)\gamma_3$，第三边方向 $\theta+\gamma_2\in[\pi/6,5\pi/6]$。这给出全部三角形。反过来整个参数立方都是所需范围内的三角形，允许使用单调性降到面上。程序 $k$ 从零编号。

* 节点 4，$d=z_0=0$。这是单位正三角形，$D=1$。方向角 $\beta$ 上 $d(y)$ 为 $|\sin 3\beta|/(3\alpha)$，$x R(y)$ 为 $\sin\beta\sin 6\beta/(6\alpha^2)$。三方向相差 $\pi/3$ 的整数倍，所以 $B$ 是同一个线性泛函取在三条单位向量上，$B_1+B_2-B_3=0$。
* 节点 1，$r_1\le1.06,\ p\le.04,\ q\ge1$（$v\ge0$ 也蕴含最后一条）。有 $u\ge r_1-.38p^2$。最高点在过第一条边两端、圆心在其左的闭单位盘内。这由对角至少 $\arcsin(r_1/2)$ 得出，或在该边的中垂线坐标直接代入圆方程。故 $v\le1-u/2\le.501$。由 (3)，$A\ge.53p$，因为 $x\ge.999,\ p/1.06\le y\le.04$，$K\ge0$，$R\ge0$ 且 $R\le y^2$。代入 $u-1-vp+A$ 即可。
* 节点 1，$o=0,\ r=r_1\le1.01$，只余 $q<1$。$w>0$ 由第三边角度最多 $2\pi/3$ 和 $s=q<1$ 得到。$w,-v\ge F(q)$ 且和为 $r$，所以两者都不超过 $.51$，$1-q\le (r^2-1)/(3(1+q))\le.34(r-1)$，$1\le r_2,r_3\le1.006$。于是 $q>.996$，两边 $y\in[.99,1]$，由 (3) 有 $|B'|\le.15,\ |C_2|+|C_3|\le1.90(1-q)$，$A\ge.28(r-1)$。将 (5) 第二行写成
$$
             r-1+A+(1-q)(B'-r)+q(C_2-C_3)
$$
即得非负。
* 节点 1，单位正三角形、$q\le.05$。$v=-F(q)$，$p=F(q)-q/2,\ u=F(q)/2+.75q$，$s\ge1$。余量为 $q(A+C_2)$。$C_2=-.389 q^2(1-q)$，$A\ge.1q$，后者由 $p\ge.97,\ .98q\le1-p^2\le.06,\ -.12\le R(p)\le0,\ u\ge.49$ 得到。
* 节点 1，若 $\gamma_3=2\pi/3$，则 $r_1=r_2=1$，$o=1/2$ 时 $p=q=D=1,\ A=0$。在 $.49$ 到 $.51$ 间，$o\le1/2$ 给 $p\le1,\ q\ge1$，反侧相反。程序只在另外两个角固定为 $\pi/6$ 的面上使用这些约束。

## 3. 节点 0 与低高度参数

辅助检验 Aux 0 给出，对 $0\le a\le1,\ 1\le r\le2$，
$$
        0\le(1-a)\lambda(a,r)\le F(a)-.5,\qquad
        B_0(F(a),a)\ge0 .                                         \tag{6}
$$
事实上检验更强的 $0\le\lambda\le .75(1+a)/(F(a)+.5)$，对 $r$ 仿射只看两端。$B_0$ 提出 $F(a)a(1-a^2)$。

节点 0 若 $p\ge1$，余量为 $-v(p-1)$。否则为 $p(C_1-C_3)$，只需看 $s<1,w>0$。设 $V=-v$。$V\ge F(q),\ w\ge F(s),\ u=V+w$。对顶角至多 $2\pi/3$ 给
$$
 \arcsin(\alpha s)+\arcsin(\alpha q)\ge\pi/3,\qquad
 s\ge s_0(p)=p/2+\sqrt{(4-p^2)/12}.
$$
第一式由用长度一代替 $r_2,r_3$ 只增大反正弦得到，第二式化简即得。可设
$$
 1-s=(1-p)c,\quad c=t_0\phi(p),\quad
 \phi(p)=\frac{2-p}{3(1-p/2+\sqrt{(4-p^2)/12})},\quad 0\le t_0\le1.
$$
这里 $(1-p)\phi(p)=1-s_0(p)$，$\phi\le.424,\ s_0\ge.577$。

令 $r_*=\sqrt{(F(q)+F(s))^2+.75p^2}$。有
$$
 \frac{C_1-C_3}{1-p}\ \ge\
 \lambda(p,1)+(r_*-1)P(p)_+-(-P(p))_+-c\lambda(s,1)\ \ge\ 0 .       \tag{7}
$$
右侧不等式为 Aux 1，在 $p=t_0=0$ 处精确取零。左侧在 $P(s)\le0$ 时用 $r_*\le r_1\le2,\ r_3\ge1$ 即得。若 $P(s)>0$，则 $P(p)\ge P(s)>0$。从 $V=F(q),\ w=F(s)$ 起分别增加这两个量，左边不减，因为 $\partial_w r_1=u/r_1\ge w/r_3=\partial_w r_3$。这也说明了为什么只用 $r_1,r_3\in[1,2]$ 会丢失关键约束。

## 4. 节点 2、3 的低高度部分

节点 2 在 $p\ge1$ 时为零。节点 3 在 $q\ge1$ 时为 $D-1+A$，是节点 1 的余量加 $u(q-1)\ge0$。若 $s\le1$，且 $p,q<1$，记 $\lambda_i$ 为各边的 $\lambda$，令
$$
 Z=u-1+A+C_2+p\lambda_1,\quad
 T_3=p\lambda_1-s\,\operatorname{sgn}(w)\lambda_3,\quad
 T_2=T_3-1+A+B'.
$$
代入 (4) 得节点 $j=2,3$ 的余量为 $qZ+(1-s)T_j$。程序 Short 分两种情况，所有参数 $h,t_0,a,b\in[0,1]$，取 $c=t_0\phi(h)$，$s=1-(1-h)c$。

* $k=0,\ w>0$。取 $h=p,\ q=(1-h)(1-c),\ v=-F(q)-a,\ w=F(s)+b,\ u=w-v$。验证 $(1-c)Z+cT_j\ge0$，乘 $1-p$ 即得。四个参数同为零时，$p=0,\ q=s=1,\ u=1$，$Z=c=0$。
* $k=1,\ w<0$。取 $h=q,\ p=(1-h)(1-c),\ u=F(p)+a,\ w=-F(s)-b,\ v=w-u$。直接验证 $qZ+(1-q)cT_j\ge0$。$q=1,a=0$ 时 $p=0,\ u=1,\ Z=0$。

两种情况的高度范围由 §3 的顶角论证及上下反射得到。$a+b\le1$ 由最长横跨不超过二而其两部分各至少 $.5$ 得到。$w=0$ 不可能。参数箱会含外接圆过大等情形，只有当整箱违反 $r_{k+1}\le2$（此处边号从一开始）、$D\ge1$ 或 $r_1r_2r_3\le\sqrt3D$ 之一时才可用此排除。单调性降面后不再作这些排除。直接代式的整个箱上三边均在 $[1,5]$ 内，两种情况下短横跨对应的两边至少一，余边横跨至少一。

## 5. 高度 $s\ge1$，第一步 $p<1$

此时节点 2 的余量为 $(1-p)Z$，节点 3 在 $q<1$ 时为
$$
                qZ+(s-1)(-v-\lambda_1).                            \tag{8}
$$
先证
$$
       Z\ge0,\qquad u-1+A+p\lambda_1\ge\lambda_1-.5 .               \tag{9}
$$
这就够了。若 (8) 的第二项为负，用 $s-1\le q$ 和 (6) 中 $-v+C_2\ge.5$ 得出非负。

记
$$
 \begin{split}
 u_r&=\sqrt{r^2-.75p^2},\quad
 H(p,r)=u_r-1+B(u_r,p)+p\lambda(p,r),\\
 W_*(r)&=W(r,\sqrt{1-r^2/4}),\qquad
 M(p)=\max_{1-p\le a\le1,\ 1\le r\le2}(1-a)\lambda(a,r).
 \end{split}
$$
由外接半径上界有 $W_i\le W_*(r_i)$。$-C_2\le M(p)$，包括 $q\ge1$。辅助检验给出
$$
\begin{array}{ll}
 \partial_r H(p,r)\ge .7
       &0\le p\le1,\ 1\le r\le1.4 \quad(\mathrm{Aux}\ 2),\\
 H(p,1)\ge M(p)& .3\le p\le1\quad(\mathrm{Aux}\ 3),\\
 H(p,r)-W_*(r)\ge\max(M(p),\lambda(p,r)-.5)
       &0\le p\le1,\ 1.4\le r\le2\quad(\mathrm{Aux}\ 4).
\end{array}                                                       \tag{10}
$$
$M$ 的上界把 $1-a$ 的单位区间等分为 4096 个闭区间，各取 $r=1,2$ 的区间上端，按前缀取最大值。$H(p,1)\ge\lambda(p,1)-.5$ 由 (6) 得到，且 $P(p)\le.343$，故 (9) 第二式已证。

只余 $p\le.3,\ r_1\le1.4$ 的第一式。若 $p=0$，必 $q\ge1$，用 $H(0,1)=0$ 即可。以下 $p>0$。若 $q<1$ 写 $q=1-t_0 p$，$0<t_0\le1$。若 $q\ge1$ 则用 $t_0=0$，下式中代 $q=1$。令
$$
 \begin{split}
 U&=H(p,1)/p-t_0\lambda(q,1),\\
 d_*(x)&=.75(2-x)/(.5+F(1-x)).
 \end{split}
$$
计算 $H(p,1)/p$ 时用 $(F(p)-1)/p=-.75p/(1+F(p))$，$B_0$ 中直接消去 $p$。有 $P(q)<0$。若 $U\ge0$，结论成立。Aux 5 在整个参数方形验证以下析取。或 $U\ge0$，或 $t_0\ge.55$ 且同时成立
$$
\begin{split}
 U-t_0P(q)(\sqrt{(F(p)+F(s))^2+.75q^2}-1)&\ge0,\\
 U+.7F(p)\left[t_0d_*(pt_0)-(1-t_0)d_*(-p(1-t_0))
                                 +.75p/(1+F(p))\right]_+&\ge0.
\end{split}                                                       \tag{11}
$$
在后者 $s\le1.135<1/\alpha$。若 $w<0$，则 $-v\ge F(p)+F(s)$，第一行正是使用 $r_2$ 下界对 $Z/p$ 的估计。若 $w>0$，则 $u\ge F(q)+F(s)$。从 $u=F(p)$ 积分 $\partial_u r_1\ge F(p)$，得
$$
 r_1-1\ge F(p)(F(q)+F(s)-F(p))_+ .
$$
由 $F(1-x)=.5+xd_*(x)$，(11) 第二行配合 (10) 给出所需结论。此处 $w$ 不可能为零。

## 6. 节点 3，$p\ge1,\ q<1$

若 $q=0$ 余量为 $-v(p-1)$。否则除以 $q$，得
$$
 u-1+A+V-(1-q)\lambda(q,r_2)+(p-1)V/q,\qquad
 V=-v=r_2\cos\psi,\quad 0<\psi<\pi/3 .                             \tag{12}
$$
Aux 7 给出（$1\le r\le2$）
$$
                    (r-1)(1+U K(r,y))\ge W_*(r)                    \tag{13}
$$
对 $0\le y\le1,\ U=r F(y)$ 和 $1\le y\le1/\alpha,\ |U|\le r/2$ 分别成立。程序检验 $1+UK$ 的下界，$r\le1.4$ 时右端系数按零计。

若 $\theta\le\pi/3$，(6) 给 $V-(1-q)\lambda(q,r_2)\ge.5$，$V/q\ge.5$。所以 (12) 至少为 $u+.5p-1+A$。$F(y)+.5y\ge1$，取 $y=p/r_1$，用 (6)、(13) 即得。

以下 $\pi/3\le\theta\le 2\pi/3-\psi$。固定 $\psi$，$q=r_2\sin\psi/\alpha$。Aux 6 检验
$$
 \frac{d}{dr_2}\big((1-q)\lambda(q,r_2)\big)
                            \le \sqrt{1-.75q^2/r_2^2}
$$
在 $1\le r_2\le2,\ 0\le q\le1$ 成立，导数中 $dq/dr_2=q/r_2$。故 (12) 可将 $V-(1-q)\lambda(q,r_2)$ 降至 $r_2=1$ 的表达式。$V/q$ 不变。又
$$
 u+(p-1)V/q
      =\frac{r_1\sin(\theta+\psi)-\alpha\cos\psi}{\sin\psi},
 \qquad \sin(\theta+\psi)\ge\alpha\ge\sin\psi.
$$
用 (13) 可同时将 $r_1$ 降至一、将 $A$ 换成
$\mathcal B(\theta)=B_0(\cos\theta,\sin\theta/\alpha)$。这里仅比较标量下界，没有主张改变边长后仍是可行三角形。

令 $\beta=2\pi/3-\psi$。$\sin$ 的凹性给出
$$
 \frac{\sin(\theta+\psi)-\sin(\beta+\psi)}{\sin\psi}
   \ge(\beta-\theta)\frac{.5-\alpha\tan(\psi/2)}{\pi/3-\psi}
   \ge (\beta-\theta)\alpha/2 .
$$
最后一步对分子用中值定理。Aux 8 检验 $\mathcal B'(\theta)\le.3$，故只需验 $\theta=\beta$。令 $a=\sin\psi/\alpha$，此时 $\cos\theta=.75a-.5F(a)$，$\sin\theta/\alpha=F(a)+.5a$。所需下界正是 Aux 9，
$$
 \frac{.75a}{1+F(a)}+F(a)-1-(1-a)\lambda(a,1)
          +B_0(.75a-.5F(a),F(a)+.5a)\ge0,\qquad 0\le a\le1 .
$$
在两个端点直接取到零。Aux 8、9 用 $d(y)=y(y^2-1)$，在这里 $y\ge1$。以上已覆盖全部节点。$\square$

## 7. 计算证明的复核方法

在 certificates/ramp 目录执行

    g++ -O3 -std=c++20 -Wall -Wextra median.cpp -o /tmp/median
    /tmp/median

不带参数执行本篇二十项和 [FreeRamp](FreeRamp.md) 的两项，任一未能验证都会中止。对照记录为

    aux   0..9    7 99 165 133 379 483 9 427 67 111
    short 2       7413 17069
    short 3       3363 2415
    all   1       58217 41935 25537
    all   4       73641 135739 37330

每个数为一次外层递归的总调用数，含内部节点，并非样本数。程序可带单个序号 1 到 22 调试，后两项单边检查的计数为 66 和 71。

* 端点为 $2^{-40}$ 的整数倍。所有端点绝对值的整数表示严格小于 $2^{60}$，加减用有符号 64 位，乘积用有符号 128 位，向外舍入，每次存储检查范围。开方后检查整数平方夹逼。$\pi$ 在 $[3.141592653589,3.141592653590]$，例如 $\pi=16\arctan(1/5)-4\arctan(1/239)$ 展开各前 12 项并用下一项夹逼。角度用 $\pi$ 为单位，在 $[0,1]$ 上由端点与内部极值包络。单点减最近的 $\pi/2$ 倍数，在 $|x|\le1$ 用 17 阶 Taylor 多项式（余弦的 17 次系数为零），余项 $1/18!<2^{-40}$。
* 对四维箱记录函数取值区间、中心区间以及各偏导区间。链式法则见 dyadic.hpp。中心仅在用 dyadic 参数的实际中点时才用于下界。Aux 2、6、8 只取导数。分段函数在分界用两侧导数的包络，若全箱在闭分支一侧即可取该分支。沿每条坐标线都是分段光滑连续的，特别地 $C$ 在 $U=0$ 附近因 $r\ge1$ 恒为零。用逐坐标中值估计可从中心下端减去各半宽乘偏导模上界。也可以将单调变量直接推向较小值的端面。零宽坐标的导数无须使用。
* 每次二分覆盖左右闭箱。若非严格正下界只能通过等号、约束排除、单调降面或继续二分解决，未设容差。遇到深度或调用数上限自动中止。三角函数、取正部和截断都不调用浮点库。编译时禁止关闭断言。
* 另以未定义行为检查重跑，并将精度从 40 位改至 43 位、选轴权重从 $.220$ 换成 $.440$ 复核，全部通过。这复查了舍入和细分的敏感性，仍共用相同证明公式。

# 从两个空位开始，负错配整网的直接删点被全局右迹严格超过

## 1. 结果

取 [CycleGrids](../../paths/CycleGrids.md) 的任一固定负错配轨道，包括任意固定公因数 $g$。写
$$
 \begin{gathered}
  s=\sqrt3,\quad M+sk=g(x+sy)(2+s)^j,\qquad
  D=3k^2-M^2=g^2(3y^2-x^2)>0,\quad \gcd(x,y)=1,\quad y>0,\\
  n=\left\lceil(M+1)(k+1)/2\right\rceil,\quad N=2Mk/g,\\
  v=k/\sqrt{M^2+k^2},\quad h=M/\sqrt{M^2+k^2},\quad
  B=v(2v-1)>0,\quad \ell=Mv=kh,\quad t(\mu)=(1+\mu B/N)/\ell .
 \end{gathered}                                                      \tag{1}
$$
在边长 $\ell$ 的物理方形中用偶格 $X=\{(iv,lh):0\le i\le M,\,0\le l\le k,\, i+l\text{ 偶}\}$。间距 $t$ 和所有得分一律换回单位方形。定义
$$
 \begin{split}
  U_p&=\min_{L\subset X,\ |L|=p}\big(S(X)-S(X\setminus L)\big),\\
  D_p(t)&=\max_{\#Y=n,\ \operatorname{sep}(Y)\ge t,\ L\subset Y,\ |L|=p}
                                                        S(Y\setminus L).
 \end{split}
$$
$D_p(t)$ 是所有能够补回至 $n$ 点的构型的最高分，原来的 $n$ 点不要求最优。

**定理 1**　存在只依赖固定轨道的 $c,\epsilon>0$，对充分大的 $k$ 和所有整数 $2\le p\le\epsilon n$，写 $L_p=p+(\log k)^2$，则
$$
 \boxed{\displaystyle
       F_{n-p}\big(t(c L_p)\big)\ \ge\ S(X)-U_p+c L_p.}            \tag{2}
$$
该结论同时提高可行间距和得分。特别地 $N(\ell T_{n-2}-1)/B\gg(\log k)^2$。

**推论 2**　对每个固定 $C$，充分大时在 $|\mu|\le C,\ t=t(\mu)\le T_n$ 的整个区间，一致有
$$
   \boxed{\displaystyle F_{n-p}(t+)-D_p(t)\ge c' L_p
                       \qquad (2\le p\le\epsilon n).}             \tag{3}
$$
更强地，可以用 $F_{n-p}(t+c' L_p/k^5)$ 替换左边的右迹。这里和以下可缩小 $c',\epsilon$。

证明推论只须用 CycleGrids §§3–4。对任意这样的闭竞争者，经对称后物理位移 $O(B)$，得分 $S(X)+O(1)$。所有含一个已删点的距离项至多 $np$ 项，故
$$
                  D_p(t)\le S(X)-U_p+O(1+p/k).
$$
而 $1+p/k=o(L_p)$ 一致成立，$B/(N\ell)\asymp k^{-5}$，所以 (2) 推出 (3)。$\square$

**全局含义。** 即使 $t$ 是原点数的精确真跳，从两个空位开始，能补回到原点数的整个闭类都严格低于少点后的右迹。这个结论也适用于参数 23 的四峰级，那里少一个点的匹配类最优者恰可补回，见 [ExactFour](ExactFour.md)。若 $n-p$ 点在此位置仍有全局真跳，闭最优者须另有构型。定理没有用全平面单缺口性质，也没有对 $F_{n-p}$ 的最优者规定标号或接触关系。

证明有两个输入。一是 [CenterWeight (1)](CenterWeight.md) 的斜向原函数在方心的值严格高于它的最小值。二是主线 [TwoVacancies 引理 1](../../paths/TwoVacancies.md) 的精确三角形松弛。后者使两个相邻空位足以允许长度 $\asymp\log k$ 的一整段横排承担斜向投影的负增量。下面先在任意可用横排上做两个位移场，一个使所有受控斜边严格伸长，另一个使得分严格上升。

## 2. 反射网格与一个横排上的斜向增量

在模 $(2M,2k)$ 的偶子格 $\mathcal T$ 上写
$$
       P=(1,1),\quad Q=(1,-1),\quad W=P+Q=(2,0),\quad
                          \mathcal I(i,l)=(i,-l).
$$
对标量函数写 $\nabla_P f(I)=f(I+P)-f(I)$，其他步同理。每一条 $P$ 循环有 $N$ 个指标。按 CycleGrids §2，以
$$
  a=(i-l)/2\bmod g,\quad b=L'k'i+R'M'l\bmod N,\quad
          M'=M/g,\ k'=k/g,\quad L'k'+R'M'=1,\ 0<L'<M'
$$
编号，$P$ 增加 $(0,1)$，$W$ 增加 $(1,Z)$，$Z=2L'k'$。有 $gZ/N=z+O(k^{-2})$，$z$ 为固定有界型无理数。

取距方心有界物理距离的内点标号 $r$。选 $z$ 的连分数分母 $q$，令
$$
  H=gq,\qquad w_a=(H-|a|)^+\quad(a\in\mathbb Z),\qquad
                       \mathcal R=\{r+a W:|a|<H\}.               \tag{4}
$$
下文 $H\le\kappa k$，其中 $\kappa>0$ 为充分小的固定常数。$\sum_a w_a=H^2$，每个模 $g$ 的剩余类上恰有 $H^2/g$。事实上 $w_a$ 是 $0\le u,v'<H$ 中满足 $u-v'=a$ 的对数。

**引理 3**　有标量函数 $f_0$ 满足
$$
 \begin{split}
   \nabla_P f_0(I)&=\frac{H^2}{gN}-
                     \sum_a w_a\,\mathbf 1_{I=r+aW},\\
          \|f_0\|_\infty&\le C H,\qquad \|\nabla_W f_0\|_\infty\le C .
 \end{split}                                                       \tag{5}
$$

**证明。** 用圆周上均值为零的锯齿
$$
      G_N(b)=\frac{(b-1)\bmod N}{N}-\frac{N-1}{2N},
      \qquad G_N(b+1)-G_N(b)=1/N-\mathbf 1_{b=0}.
$$
在 $I$ 的层上取
$$
       f_0(I)=\sum_{a:\,r+aW\text{ 与 }I\text{ 同层}}
                         w_a G_N(b(I)-b(r)-aZ).
$$
第一式直接成立。在任一固定剩余类连续取 $q$ 项锯齿，不加权的和一致 $O(1)$。确实相位步长为 $\pm gZ/N$，与 $\pm z$ 只差 $O(k^{-2})$。用分母 $q$ 的收敛分数代替 $z$，这 $q$ 个相位距相应等距网各为 $O(1/q+q/k^2)=O(1/q)$。跨过锯齿跳点的项有界个，其余误差之和也有界，平移等距网上的锯齿总和本身有界。

将 $a$ 写成 $u-v'$，固定 $u$，同层的 $v'$ 正好提供上述 $q$ 项，故 $f_0=O(H)$。再取 $\nabla_W$，换下标后锯齿系数为 $w_{a+1}-w_a$，在 $[-H,-1]$ 为一，在 $[0,H-1]$ 为负一。这两段在本层各有 $q$ 项，得到第二个上界。$\square$

这一计算中 $H^2/(gN)$ 是每一条非例外斜边实际得到的投影增量系数。若只把负步放到若干相隔较远的位置而不控制相邻横步，不能从这一式单独推出可行性。

## 3. 把得分增量放在斜向原函数较低的位置

令 $\pi(i,l)=(i/M,l/k)$，在二周期环面上计算。使用 [VacancyScore (6)](../../square/VacancyScore.md) 的连续零均值函数 $\Phi$，它在各坐标以一为周期，$\Phi(-x)=\Phi(x)$。最后的对称性也由方程的右端为奇函数及无理方向上零均值解的唯一性推出。令 $o=(1/2,1/2)$。

**引理 4**　有固定正数 $\tau,\Delta_0$。取 $m=\lfloor \tau k\rfloor$，将 (4) 的 $\kappa$ 取充分小。对充分大的 $k$ 有
$$
       \Phi(\pi(r+aW))-\Phi(\pi(r+aW+mP))\ge\Delta_0
                                             \qquad(|a|<H).       \tag{6}
$$
另有 $\|f_1\|_\infty\le H,\ \|\nabla_W f_1\|_\infty\le1$ 的函数满足
$$
        \nabla_P f_1(I)=\sum_a w_a
          \big(\mathbf1_{I=r+aW+mP}-\mathbf1_{I=r+aW}\big).         \tag{7}
$$

**证明。** [CenterWeight](CenterWeight.md) 给出 $\Phi(o)-\Phi(131/250,23/50)>.00014$。在模一方形上 $o+(\tau/s,\tau)$，$\tau>0$，经过该点的任意小邻域。取固定 $\tau$ 使此处的差大于 $.00013$。用 $m/M\to\tau/s,\ m/k\to\tau$ 和一致连续性，取小 $\kappa$ 后得到 (6)，可取 $\Delta_0=.0001$。

考虑
$$
        (a,b)\longmapsto r+aW+bP,\qquad
                      |a|\le H+1,\quad 0\le b\le m+1 .
$$
对充分小的固定 $\kappa$，这个映射在所写整数矩形上是单射。若重号，必有 $b-b'=2k t$ 及 $a-a'=M u-k t$，其中 $t,u$ 是有界整数，界可先按 $\kappa\le1$ 取得。除 $(u,t)=(0,0)$ 外，$|su-t|$ 在此有限表中有正下界。取 $2\kappa$ 小于该下界的一半即可。

故可以在 $r+aW+bP,\ |a|<H,\ 1\le b\le m$ 取 $f_1=-w_a$，其余取零。多留的一圈保证每个有非零端点的 $W$ 边及 $P$ 边都按矩形中的两个参数计算。由此得全部结论。$\square$

## 4. 真实的墙、边长和得分

**引理 5**　有常数 $\kappa,c_0,C_0>0$，使任意 (4) 中的 $H\le\kappa k$ 都有整网变形 $\widehat X$，物理位移至多 $C_0 BH$，各点都在方形内，且
$$
 \begin{split}
      S(\widehat X)&\ge S(X)+c_0 H^2,\\
      |Y_i-Y_j|_{\rm phys}&\ge1+c_0 B H^2/N
                \qquad(i\ne j,\ i,j\notin\mathcal R).            \tag{8}
 \end{split}
$$
$Y_i$ 代表变形后的实际点。第二式不约束接触 $\mathcal R$ 的点对，第一式计入整网。

**证明。** 取 $F=\beta f_0+f_1/4$，其中固定 $\beta>0$ 充分小。令
$$
      f(I)=\tfrac12(F(I)-F(-I)),\quad
      J=(1/(2v),1/(2h)),\quad\bar J=(1/(2v),-1/(2h)),
         \qquad U_I=B(J f(I)+\bar J f(\mathcal I I)).
$$
$U$ 满足向量反射，墙上的法向严格为零，其余点因 $BH=O(1/k)$ 也留在方形内。由 (5)、(7) 有
$$
  \|f\|_\infty\le C H,\quad \|\nabla_W f\|_\infty\le1/2,\quad
                        \sum_{\mathcal T}|\nabla_P f|\le C H^2 .
$$
$P$ 步上 $\nabla_P f(I)$ 是 $\nabla_P F(I),\nabla_P F(-I-P)$ 的平均。只要该边折回原方形后两端均不在 $\mathcal R$，就至少为 $\beta H^2/(gN)$。其余反射像产生的例外也都碰到同一段实横排。

$P$ 边在原单位方向 $(v,h)$ 的新投影为 $1+B\nabla_P f(I)$，$Q$ 边用 $\mathcal I$ 反射。$W$ 边的水平新投影至少为
$$
       2v-B/(2v)=1+B/(2v).
$$
其余点对有固定正的初始余量。因 $H^2/N$ 有界，得到 (8) 的间距部分。这个投影论证不使用二阶长度修正。

对得分，用 CycleGrids (9) 的第一等式给出
$$
 S(\widehat X)-S(X)
       =-\frac{nB}{4}\sum_{\mathcal T}\Phi(\pi(I))\nabla_P f(I)
                                                    +o(H^2).       \tag{9}
$$
这里说明在 $H$ 随网格增长且横排尚未删去时的适用性。只对一阶项用 $f/H^2$ 作该文的分部求和，它有全群零均值、上确界及每层总变差一致有界。离散原函数一致逼近、漏掉的常频与墙切向项估计只用这些条件和反射。没有将不满足分离度的辅助点代入该文 (7) 的非负性或 (9) 的第二等式。把所得一阶项乘回 $H^2$ 即得 (9)，实际距离和的二阶误差至多 $O(n^2 B^2 H^2/\ell^2)=O(H^2/k^2)$。也可由距离凸性直接使用一阶下界。

因 $\pi(-I-P)=-\pi(I)+O(1/k)$，取奇部在 (9) 中只花 $o(H^2)$。$f_1/4$ 对负的加权和贡献至少 $\Delta_0 H^2/4$，而 $\beta f_0$ 的绝对贡献至多 $2\beta\|\Phi\|_\infty H^2$。先在横步约束内再减小 $\beta$，使后一项至多 $\Delta_0 H^2/8$。因 $nB/4\to Ds/128>0$，得到 (8) 第一式。$\square$


## 5. 应删除哪些点

**引理 6**　有固定 $\rho,\epsilon>0$ 和 $p_0$。当 $p_0\le p\le\epsilon n$ 时，每一组达到 $U_p$ 的删除集都包含距方心物理距离 $\rho\sqrt p$ 以内的全部标号。当 $2\le p<p_0$ 时，指定两个相邻而距方心有界的标号必须删除，费用增加至多 $O(1)$。

**证明。** 以物理方心为原点，记 $C(a)$ 为物理向量 $a$ 处的点到 $X$ 的单位方形距离和，包括可能为零的自项。在整个方形
$$
      c_1 |a|^2-C_1|a|\le C(a)-C(0)
                                     \le C_1(|a|^2+|a|).          \tag{10}
$$
下界用 [SignedVacancy (5)](SignedVacancy.md) 后的强凸性估计。对任意方向，离相应直线有固定单位距离的点占固定正比例。方心的线性项有界，由方向平均的 $O(1/k)$ 黎曼误差即得，中心自项取零次梯度。上界由非零物理格向量的倒长度和为 $O(k)$ 得出，使用
$|x+a|\le|x|+\mathcal K(x)\cdot a+|a|^2/(2|x|)$；若有中心自项则另计 $|a|/\ell$。

若最优删除集遗漏了 $|b|\le\rho\sqrt p$ 的标号，取其中最远的标号 $a$。由面积计数 $|a|\ge c_2\sqrt p$（$p$ 充分大）。改为删除 $b$ 的费用变化至多
$$
   C(b)-C(a)+(p-1)|a-b|/\ell
   \le -c_1|a|^2+C_1(|a|+|b|+|b|^2)+p(|a|+|b|)/\ell .
$$
先取小 $\rho$，再取小 $\epsilon$ 以控制 $\sqrt p/\ell$，最后取大 $p_0$，上界严格为负。对有界的 $p$，同样的交换上界在 $|b|$ 有界时至多为常数，逐次强制两个标号即可。$\square$

## 6. 把横排嵌进真实构型

选 $A,B_1$ 为原格在方心附近的两个水平相邻标号。以下令 (4) 的 $r=A$。先将 $p_0$ 增大，使引理 6 的大 $p$ 情形必删除这两个标号。两种情形均取删集 $\mathcal D$ 包含 $A,B_1$，费用至多 $U_p+O(1)$。写
$$
                    R=\max(\sqrt p,\log k).
$$
选 $H=gq\asymp R$，上界 $H\le c_2'R$ 中的常数可指定得充分小。因为 $z$ 有界型，取 $q$ 为不超过 $c_2'R/g$ 的最大收敛分母即可。先固定这个小常数，再把 $\epsilon$ 进一步取小，可保证 $H\le\kappa k$。

若 $\sqrt p\ge\log k$，引理 6 保证整个 $\mathcal R$ 被删，直接用引理 5。若 $\sqrt p<\log k$，只需真实删除 $A,B_1$ 就可以处理 $\mathcal R$。考虑同一标号的单位三角格，水平单位步、竖直排距 $s/2$。以 $A,B_1$ 为一边取中央基本三角形，按 [TwoVacancies 引理 1](../../paths/TwoVacancies.md) 取同心扩张后边长 $L$ 为不超过 $(\log_2 k)/60$ 的最大二的幂。该三角形内切半径 $L/(2s)$，故先前的 $c_2'$ 可取到使 $\mathcal R$ 完全在其中。此时 $H\asymp\log k$。

在单位三角格上用该引理，除 $A,B_1$ 外，三角形内的所有标号都作移动，外部固定。移动长度总和小于 $1/10$，任何涉及三角形内保留点的距离至少为
$$
                           1+2^{-30L}\ge1+k^{-1/2}.                \tag{11}
$$
在引理 5 的变形后，再把这些**移动向量**加到对应实际点，最后删去 $\mathcal D$。局部原格与单位三角格有 $O(k^{-2})$ 的单位边误差，另有 $O(BH)$ 的变形，故在原单位接触对上 (11) 仍保留至少 $k^{-1/2}/2$ 余量。非原单位对由 $\sqrt3-O(k^{-2})$ 的原始最小长度、$o(1)$ 变形及总移动量小于 $1/10$ 直接处理。两个都在三角形外的保留点沿用 (8)，墙也未受影响。因此两种情形的剩余点都达到物理间距
$$
                              1+c_3 B R^2/N .                      \tag{12}
$$

最后比较实际得分。由引理 5 后再删 $\mathcal D$，所得至少为
$$
             S(X)-U_p+c_0 H^2-O(1)-O(p n BH/\ell)
       =     S(X)-U_p+c_0 H^2-O(1)-O(pH/k).                        \tag{13}
$$
这里距离费用的粗 Lipschitz 界已经足够。双空位的额外移动只在小 $p$ 情形出现，在已删去 $\mathcal D$ 的构型上计算。距方心 $O(R)$ 内任一点的物理得分梯度为 $O(1+R+p/k)$。原格的界由方向核的黎曼估计及方心梯度为零得到，亦可用 (10) 和凸性在半径 $R+1$ 上取差商。对引理 5 的变形，成对方向核变化的绝对和至多 $O(BH k)$，由倒长度求和，再除以 $\ell$。删去 $p$ 点的影响至多 $p/\ell$。故由凸性和额外移动的总长度，额外损失至多 $O(R)$。

因 $H\asymp R$，(13) 中 $pH/k$ 相对 $H^2$ 为 $O(\sqrt p/k)$，通过缩小固定 $\epsilon$ 吸收。其余误差为 $o(R^2)$，因为 $R\ge\log k$。最后 $R^2\le L_p\le2R^2$，(12)、(13) 证得定理 1。$\square$

## 7. 尚不能作出的推断

* (3) 无须假设空洞的最优位置。所构造的中央松弛只提供一个下界。
* 在 $p=1$ 时没有相邻的两个空位，不能用第 6 节的二的幂扩张。[参数 23 的精确补全](ExactFour.md) 说明也不能原样把 (3) 加进单空位匹配类。
* 本文没有得到相邻点数之间的跳数单调性，更没有由可补全类的失败推出 $J(n-p)=0$。要研究少点后新产生的跳跃，须估计不容补全的全局闭构型及其右迹。

## 8. 一条固定反射路的独立证书

引理 4 中可直接取
$$
              \tau=\frac{1741}{250}=6.964 .
$$
写 $o=(1/2,1/2)$。下述检验不需要 CenterWeight 的双 Fourier 级数。
$$
   .000216163 <\Phi(o)-\Phi(o+(\tau/s,\tau))<.000216164.           \tag{14}
$$
这给出另一条短证明路线，也允许在引理 4 中改取 $\Delta_0=.0002$ 并相应缩小 $\kappa$。

由 VacancyScore (6) 或 [InfiniteJumps §2.1](../../square/InfiniteJumps.md) 的沿线积分，用 $x=\{1/2+t/s\},y=\{1/2+t\}$，有
$$
 \Phi(o+(\tau/s,\tau))-\Phi(o)
               =\int_0^\tau \left(\frac4s\mathcal U_x(x,y)
                                     +\frac43\mathcal U_y(x,y)\right)\,dt.
$$
第一式作为分布恒等式时，先卷积再沿线积分，只有有限个过墙时刻，右边一致有界，可用控制收敛。置
$$
       F(x,y)=\tfrac12\big(y\sqrt{x^2+y^2}
                              +x^2\operatorname{arsinh}(y/x)\big).
$$
在 $x=0$ 按连续性取值。原方形方向核先沿横坐标积分，得
$$
 \mathcal U_x(x,y)=F(x,y)+F(x,1-y)-F(1-x,y)-F(1-x,1-y).
$$
$\mathcal U_y$ 交换两轴。将积分区间按两坐标过墙时刻分成十二段。

对每项写 $x=x_0+ut,\ y=y_0+vt$，$r^2=x^2+y^2=A w^2+B_0$，$w=t-t_c$，$t_c$ 使 $r$ 最小。写 $x=p+uw,\ y=q+vw$。$B_0>0,\ u\ne0$。令 $I_j$ 是 $w^j/r$ 的原函数，可取
$$
 I_0=\operatorname{arsinh}(\sqrt A\,w/\sqrt{B_0})/\sqrt A,\quad
 I_1=r/A,\quad
 I_j=(w^{j-1}r-(j-1)B_0 I_{j-2})/(j A)\quad(j=2,3).
$$
对反双曲正弦项分部积分，$F$ 的原函数为
$$
 \frac{x^3}{6u}\operatorname{arsinh}(y/x)
 +\frac{q A I_2+q B_0 I_0+v A I_3+v B_0 I_1}{2}
 -\frac{v x_0-u y_0}{6u}(p^2 I_0+2pu I_1+u^2 I_2).
$$

[diagonal_work.py](../certificates/diagonal_work.py) 用尺度 $10^{36}$ 的整数区间代入上下限。平方根取整数上下界，$\operatorname{arsinh}$ 用半角公式降到自变量绝对值至多 $1/4$，再改用 $2\operatorname{arctanh}$ 的级数，检查新自变量绝对值小于 $1/8$。保留到四十七次幂的尾部小于 $4/8^{49}<10^{-36}$。$x$ 的区间碰到零时用 $|x^3\operatorname{arsinh}(y/x)|\le x^2|y|$。所得积分在
$$
 10^{-36}[-216163470902865883936523757256683,
                         -216163470902865883936523757227724]
$$
内，证得 (14)。把尺度提高至 $10^{40}$ 也得到同样的严格比较。$\square$

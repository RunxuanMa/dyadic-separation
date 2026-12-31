# 两侧各向近墙缩放，并在孔尖倒推接头

本篇只解决一个几何延拓问题。在源孔有外部余量处给定光滑投影场，目标标号却一直取到原孔，甚至略进孔内。若从孔中心统一放大自变量，近墙处会读到墙外的横移，符号可能不合要求。这里分别向两侧竖墙作相似变换。它保持三向投影及墙面条件。靠近孔顶和孔底，先从外面的整排读一个标量场，再沿实际标号倒推。薄层费用用局部质量支付。

## 1. 记号

用 $s=\sqrt3$，在本篇用 $(x,w)$ 作平面坐标，$w=(y-1/2)/s$，离孔距离也在此坐标中量。写 $\xi=x-1/2$。设 $K$ 是关于两轴对称的孔，中心 $(1/2,0)$，紧含在 $|\xi|,|w|<.02$ 中。沿用 [SlitTables](SlitTables.md) 的小正孔紧带，有一致的正内径、$C^2$ 界和正曲率上下界。令 $D=\max_K w$。左上弧写作 $w=f(x)$，$f$ 递增，靠顶时 $D-f(x)\asymp(1/2-x)^2,\ f'(x)\asymp1/2-x$。常数可依赖紧带。取 $D<a_*<.03$ 且 $a_*-D$ 有固定下界。

取 $\delta\to0,\ m\delta^3\to\infty$。在 $0\le x\le1,\ |w|\le .04,\ \operatorname{dist}(z,K)\ge60\delta$ 上给光滑或局部 Lipschitz 场 $(u,v)$，归一物理位移为 $(s u,v)$。要求
$$
     \partial_x u\ge0,\qquad
           (\partial_w\pm\partial_x)(v\pm u)\ge0,\qquad
     u(0,w)=u(1,w)=0,\qquad u=0\quad (|w|\ge D+20\delta).          \tag{1}
$$
沿可用线段单调即可。另要求模至多 $C\delta^{-2}$，Lipschitz 常数至多 $C\delta^{-3}$，在距孔为 $O(\delta)$ 的可用处有
$$
       |u(z)|+|v(z)|\le o(1)+C\delta^{-2}
                             \int_{B(z,3\delta)} d\mu,\qquad
       \mu\{10\delta\le\operatorname{dist}(\cdot,K)\le C_*\delta\}
                                               =o(1).             \tag{2}
$$
这里 $\mu$ 为正测度，$C_*$ 取足够大的固定常数，可由本篇构造及孔带预选。只在所用到的固定倍范围要求第一式。取
$$
          K^-=\{z\in K:\operatorname{dist}(z,\partial K)>\delta\}.
$$
格标号 $x=i/(2m),\ w=(j-k/2)/(2m)$，$i+j$ 取同一奇偶类，横步长 $1/m$，斜步增量为 $(\pm1,1)/(2m)$。

**定理 1**　取 $|w|\le a_*+O(1/m)$ 中所有 $K^-$ 外的格标号，含竖墙。在这些标号上可取 $\tilde u,\tilde v$，模至多 $C\delta^{-2}$，满足
$$
 \begin{split}
         &\tilde u=0\quad(x=0,1),\qquad \Delta_{\to}\tilde u\ge0,\\
         &\Delta_{\pm\nearrow}(\tilde v\pm\tilde u)\ge0 .
 \end{split}                                                       \tag{3}
$$
第二行分别指向右上和向左上。每条两端都在域内的格邻步均计。存在固定 $A,B>0$，置 $r=1-A\delta,\ t_0=D-10\delta$，有以下具体公式。

* 在 $|w|\ge t_0$，$\tilde u=0,\ \tilde v=v(x,w+\operatorname{sgn}(w) B\delta)$。
* 在 $|w|<t_0$，左半取 $(u,v)(rx,rw)$，右半取 $(u,v)(1-r(1-x),rw)$，只有上下尖附近的例外集合 $\mathcal C$ 另赋值。该集合离孔边至多 $C\delta$，包括向内的部分，且
$$
                   m^{-2}\sum_{\mathcal C}
                           (|\tilde u|+|\tilde v|)=o(1).          \tag{4}
$$
所有直接读场的位置离孔至少 $60\delta$。此外只要目标点离孔边至多任意预定固定倍 $\delta$，相应的直接读数也满足 (4)，在 (2) 中先相应增大 $C_*$ 即可。

## 2. 确定不能直接读场的标号

上下、左右可分别反射。左上考虑 $w\ge0$。横坐标、纵坐标反射时，分别变号对应的位移分量。取 $A=10^6,\ B=10A$，充分大 $m$ 后 $r>0$。$|w|<t_0$ 时，两侧标号横向相距至少 $c\sqrt\delta$，因为 $K^-$ 在中轴上达到 $D-\delta$ 的高度且顶部有一致曲率界。亦可由 $K$ 中与顶点内切的定半径圆向内缩 $\delta$ 得到。因此两半可以分别处理。

左上令 $x_b$ 为 $f'(x_b)=1/4$ 的位置。在 $x\ge x_b$ 的近顶弧下用
$$
             \varphi(x)=\frac{f(rx)+1000\delta}{r}.
$$
只在 $x\ge x_b$，$0\le w<t_0$，$w<\varphi(x)$ 的保留标号上改为另赋值。此即 $\mathcal C$ 的左上部分。对充分大 $m$，$0\le\varphi'\le1/3$，且 $\varphi(x)-f(x)=O(\delta)$。左端 $x_b$ 的一个固定邻域没有这样的标号，因为 $x_b\ge.48$，$f'(x_b)=1/4$，$f\le.02$，向左缩放的贡献严格占优。具体地，只要在相应邻域 $f'>.20$，$f(rx)\le f(x)-.20 A x\delta$，而 $f(x)-w\le2\delta$ 对 $K^-$ 外的相关内点成立。$w=0$ 的一个固定邻域也没有改值。各改值点都有
$$
                0<\varphi(x)-w\le C\delta .                       \tag{5}
$$
这里 $f(x)-w\le2\delta$ 来自有界斜率，外点可直接用 $w\ge f(x)$。

核对可用余量。在靠近这段弧且 $w\ge\varphi(x)$ 时，源点距图的竖差至少 $1000\delta$，故离孔至少 $100\delta$。在远离顶弧一侧的边界附近，外法向 $n$ 的水平分量 $n_x\le-.2$，$x\ge.47$，所以 $n\cdot(-x,-w)\ge.07$。按最近边界的支撑线比较，缩放后即使原来在孔内深 $\delta$，仍有大于 $100\delta$ 的余量。两种验证在 $x_b$ 附近重叠。远离孔者直接有余量。这些估计可对端点加固定格步缓冲而保持 $60\delta$ 的要求。$\mathcal C$ 在同一行是靠中心线一侧的一段，因 $\varphi$ 递增。在 $w<t_0$ 的两保留端间，向上斜步不可能从直接读值处进入改值处，由 $\varphi'\le1/3$。在两端直接读值时，映像步整个可用，按 (1) 可比。

## 3. 标量接头

在 $w\ge t_0$ 直接读 $v(x,w+B\delta)$，$u$ 为零，满足 (3)。看跨过 $t_0$ 的斜步，其下端在 $w<t_0$ 且未改值。左半有 $u(rx,rw)\ge0$，从左墙沿横段即得，因源孔水平截面是以中轴为中心的区间。从 $(rx,rw)$ 沿右上方向走到 $w_s=D+100\delta$。沿路余量足够，因为在 $O_{A,B}(\delta)$ 长度内若靠近孔，必在顶端 $o(1)$ 邻域，图斜率至多 $1/3$。此路径在实际方形内，起点离中线至少 $c\sqrt\delta$。到达处 $u=0$，故所到 $v$ 至少为起点的 $v+u$。从这里到上端的取值点有
$$
   |\Delta x|\le A\delta+(w_s-rw)+1/m
                                      \le w_{\rm upper}+B\delta-w_s .
$$
在这段的全部高度 $u=0$，按 (1) 的标量锥序比较，所取 $\tilde v$ 不小于 $v+|u|$，对两种斜步均足够。标量锥序可沿两条斜线折行，或在有导数处用 $v_w\ge|v_x|$。靠墙折行可先朝内走，或用墙面偶反射。右半和下侧相同。

这里没有把竖墙上的 $v$ 当作随 $w$ 不减。投影场的 $u_x$ 可以抵消负的 $v_w$。先走到整排再使用标量比较是必要的步骤。

## 4. 由高向低补值

在左上把 $0<w<t_0$ 按距 $t_0$ 的距离分成高度 $\delta$ 的小段 $I_j$，$j=0,1,\ldots$，端点任取一致的半开约定。写
$$
          d_j=\frac{\delta}{\sqrt{(10+j)\delta}}.
$$
只看含有改值标号的小段。在该段每个有改值的格行，存在 $x_s(w)=\varphi^{-1}(w)$，且 $x_b<x_s(w)<1/2$。事实上若有改值，$\varphi(x)>w$ 而 $w\ge f(x)-2\delta\ge f(x_b)-2\delta>\varphi(x_b)$。令
$$
           U_j=\max_{w}\ u(rx_s(w),rw)\ge0
$$
最大取遍该段的这些格行。将该段所有左上改值标号的 $\tilde u$ 置为 $U_j$。同一行内更靠左的直接读数至多 $U_j$，因为从墙到该迹点的横段均可用。横步成立。

按 $w$ 从高到低递推，令
$$
 \tilde v(z)=\min\Big(\{0\}\cup
            \{\tilde v(z')-|\tilde u(z')-\tilde u(z)|:
               z'\text{ 是保留的向上斜邻居}\}\Big).               \tag{6}
$$
上邻居均已赋值。由第 2 节无从直接读数处向上进入的斜步，故 (3) 全部成立。对 $\mathcal C$ 内任一向上路径，(5) 的正差每步至少减 $1/(3m)$，故至多 $C m\delta$ 步，至多通过有界多个相邻小段。段内 $\tilde u$ 不变。展开 (6) 得
$$
 |\tilde v(z)|\le 2\sum_{|j'-j|\le C}U_{j'}
       +\max_{\rm exit}(|\tilde v|+|\tilde u|),                    \tag{7}
$$
没有定义的 $U$ 及空出口最大值作零。出口为首次直接读数处，可以包括跨过 $t_0$ 的上端。其源点距 $z$ 为 $O(\delta)$。特别，(7) 给出所需上确界。其余三处反射构造，反射只需保持局部邻步，不要求整张格表反射后奇偶类不变。

## 5. 迹的费用

每段的改值标号投到横轴的跨度至多 $C d_j$。为见此，(5) 和 $|\varphi-f|\le C\delta$ 给出 $f(x)=w+O(\delta)$。若 $10+j$ 至多某个大常数，用二次弧界即可。若更大，则在这些点及其横坐标之间 $f'\asymp\sqrt{(10+j)\delta}$，由中值定理得结论。故每段标号数至多 $C m^2\delta d_j$，相距有界段的 $d_j$ 可比。

在取到 $U_j$ 的迹点 $(x',w')=(rx_s(w),rw)$ 有
$$
       D-f(x')=D-w+A\delta w+1000\delta\asymp(10+j)\delta.
$$
在其右边长 $c d_j$ 的横段，取一致小的 $c>0$，尚未到中轴，弧高增长至多 $100\delta$。这是由 $1/2-x'\asymp\sqrt{(10+j)\delta}$ 及 $f'(x')\le C\sqrt{(10+j)\delta}$ 得到的。在这整段 $u\ge U_j$，源点距孔在 $100\delta$ 与 $C\delta$ 之间。沿横段积分 (2)，任一质量点被覆盖的长度至多 $6\delta$，所以
$$
      \delta d_j U_j\le o(1)\,\delta d_j+
       C\mu\{10\delta\le\operatorname{dist}(\cdot,K)\le C_*\delta,\
                \operatorname{dist}(w_{\rm point},r I_j)\le3\delta\}.
$$
纵向重叠有界，$\sum_j\delta d_j\le C$，故 $\sum_j\delta d_j U_j=o(1)$。这也支付了 (7) 的第一项。仅用圆盘上的上确界估计这条迹，会在靠近顶点处丢掉 $d_j/\delta$。

对 (7) 最后一项所涉及的全部出口，(2) 的球都包含在 $B(z,C\delta)$ 中，且位于同一加宽的孔边薄层。所以可用该球与薄层交集的质量一次控制最大值。格标号的球重叠度至多 $C m^2\delta^2$，求和乘 $m^{-2}$ 即得 $o(1)$。对任意预定厚度 $C'\delta$ 内的直接读数同理。这证明了 (4) 和定理。$\square$

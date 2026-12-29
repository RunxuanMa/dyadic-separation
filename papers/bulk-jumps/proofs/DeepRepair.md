# 在原网格修复接近根号级的亏损

[RowRepair](RowRepair.md) 只要求在 $E$ 有一个亏损至多 $m^{.001}$ 的构型。本篇使允许的亏损依赖能量改变量 $\epsilon$ 和中带空间余量 $r$，最大可到小常数倍的 $\sqrt m$。原配置只作输入，不需要在真实的最优者之间作连续选择。

## 1. 定理

用 [MovingSquares](MovingSquares.md) 的孔面积带、$1.28\le E\le1.31$，另取 $0<c_0\le mg\le .51$。源点数为 $j$，斜向支撑值 $R$ 用当前边长 $\ell$，目标点数为 $n$，$R'$ 用 $m$，两者均在同一网格及同一固定紧带。记
$$
  D_n(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n,\quad
    D_n^+(E)=(\mathcal B_n(m)-F_n(t_m(E)+))/n .
$$

**定理 1**　存在一致正数 $c_*,\epsilon_0,c_1,C$。设
$$
 \begin{split}
       m^{-1/6}\le\epsilon\le\epsilon_0,\quad
         \tau=\epsilon^2,\quad \tau\le r\le\epsilon,\quad
                         |R-R'|\le c_1 ,\\
        d_{{\rm cl},j}(E)\le c_*\sqrt m\,(\epsilon r)^{3/2}.
 \end{split}                                                       \tag{1}
$$
令 $E'=E-5\cdot10^5\epsilon$。对充分大网格有
$$
 \begin{array}{ll}
 R'\ge R+12r
       &\Longrightarrow\quad D_n^+(E')\le C,\\[1mm]
 r=\tau
       &\Longrightarrow\quad
              D_n^+(E')\le C\big(1+\sqrt m\,(R-R')_+^2\big).
 \end{array}                                                       \tag{2}
$$
第二项在 $R'\ge R-\tau/2$ 时也有 $D_n^+(E')\le C$。特别地，对同一点数，
$$
 \boxed{\quad
       d_{\rm cl}(E)\le c_*\sqrt m\,\epsilon^{9/2}
          \quad\Longrightarrow\quad D^+(E-5\cdot10^5\epsilon)\le C .
        \quad}                                                     \tag{3}
$$
第一项取 $r=\epsilon$ 则可用 $c_*\sqrt m\,\epsilon^3$，要求目标孔稍大。左端亏损界允许用任一可行见证。下文 $c_*,\epsilon_0,c_1$ 均可逐步减小，只作有限次，常数与 $m,\epsilon,r$ 无关。

## 2. 实际端排

设 $A=R+10r$，按 [EvenRoutes 定理 1](EvenRoutes.md) 在
$$
                   [\tau,T-A-10\tau]
$$
选取两半实排。沿用该文 $b=\lceil m^{.22}\rceil,a=m^{-.02}$。每半保留的长排数为
$$
                   N=(T-A-11\tau)m+o(m\tau).
$$
原末排的位置为 $|w|=A+10\tau+o(\tau)$，因 $k/(4m)=T+O(m^{-2})$。全部切口比较误差和以及切排 $s_j$ 和为 $O(1/b)=o(\epsilon)$。用 $\epsilon\ge m^{-1/6}$。现在证明第一排及两末排的向内高度满足
$$
 \begin{split}
      V_{\rm first}(x)&\ge -\epsilon,\\
      V_-(x)+V_+(x')&\le1+\epsilon
                \quad\text{若两列在中线同侧且 } |x-x'|\le 2A+\tau .
 \end{split}                                                       \tag{4}
$$
两侧分别含中线。这里 $x=i/(2m)$，两末排分别由下、上墙向内。

**第一排。** 在 $[\tau/3,\tau/2]$ 中取一条有缓冲的长排，$s_j\le C/(m\tau)$，避开 MovingSquares §2.1 中两方向坏线所需的横排。具体地，用该文的**固定余量**估计，将总投影费用大于 $c_2\epsilon$ 的线及触盘线均列为坏线，$c_2$ 取充分小的固定正数。坏线数
$$
        O(m^{.01}d+d^2/(c_2\epsilon))=o(m\tau)+
                          O(c_*^2 m\tau\,r^3/c_2)
$$
可小于 $m\tau$ 的任意指定小比例。第一排的任一列都能在这条更早的排上选到横距至多 $\tau/32$ 的长排列，使过点的两条斜线都好，且两点满足 EvenRoutes (7) 的偶数条件。因为所需横号可取指定的模四余数，仍有 $\gtrsim m\tau$ 个选择。

从这个较早点到近墙镜像的四段路径仍可同时避开坏线。可选横步的平均代价为 $o(\epsilon)$，因为 MovingSquares §2.1 的 $m^{-1/2}\epsilon^{-1}\log(2m)=o(\epsilon)$。每次转向的长排横移至多 $C c_2\epsilon+O(1/m)$。于是较早点的 $V\ge-\epsilon/2$。到第一排的比较用 EvenRoutes (8)，代价 $O(1/b+b/m+1/(m\tau))=o(\epsilon)$，得第一式。

**两末排的比较准备。** 各从末排再向中带走时间 $[\tau,1.1\tau]$，在其中固定一条有缓冲且 $s_j\le C/(m\tau)$ 的长排。记新排高度绝对值为 $A_\pm$，则
$$
              A+8\tau\le A_\pm\le A+10\tau .
$$
待比较的原列 $x,x'$ 可以各移至新排的任一距原列不超过 $\tau/8$ 的列 $X,Y$，仍在方形中。两处向内高度减小至多 $o(\epsilon)$，由 EvenRoutes (8) 及该文 §4 末尾的两步奇偶调整。调整放在原末排一端，那里前后四排的 $s_j$ 总和是 $O(1/b)$。各处 $D'\ge 200b$ 且横号变化量至多 $D'/4$。因而 $X,Y$ 均可在 $\gtrsim m\tau$ 个位置中独立选择，且各可预定单位列奇偶性。

从此用下墙起算的向上竖位移 $V^*$，上侧为 $V^*=(\ell-\alpha k)/g-V$。在余量 $c_3 r$ 处用 MovingSquares (1)。按前述 $c_2\epsilon$ 阈值计坏线，三向合计至多
$$
      C\left(m^{.01}d/r+\frac{d^2}{c_2\epsilon r^3}\right)
                  \le o(m\tau)+C(c_*^2/c_2)\,m\tau .             \tag{5}
$$
$c_3$ 足够小而固定。先选 $c_2$，再选 $c_*$，可要求所有指标概率至多 $C/(m\tau)$ 的固定多次选线同时成功。新排的所选点均能用上面的有缓冲标号，若中间路线用另一套盘，在两套都保留的位置有相同标号。新排整个排号不必避开 (5) 的盘投影，只要求所用线段避盘。一般位置墙加宽误差除以 $g$ 为 $O(m^{-3})$，沿有限条线允许的逐步误差也远小于 $\epsilon$。

## 3. 两种跨孔路线

设 $x,x'\le1/2$。右半经反射同证。

**转点在墙内。** 若 $x+x'\ge A_-+A_++\tau$，用
$$
                   \max(X-A_--w,\ Y-A_++w)
$$
作标号横坐标。两斜段都存在，转点为正。取 $X,Y$ 的单位列奇偶使转点是长排。两斜段及转点到左墙的横段都在
$$
                     x(w)\le 1/2-R-9r+|w| .
$$
因此与源孔及镜像有 $\gtrsim r$ 余量。两段所在线号及转点排号各有概率上界 $C/(m\tau)$，因为固定其中一个端列后转点排号随另一列单射变化。可使三段全好。在转点从左墙比较得 $U_{\rm turn}\ge-Cc_2\epsilon$。沿第一段用 $V^*-U/\sqrt3$，沿第二段用 $V^*+U/\sqrt3$，如 [RowIslands (9)](RowIslands.md)，得 $V^*_{\rm end}-V^*_{\rm start}\ge-Cc_2\epsilon-o(\epsilon)$。这里用到的是转点横移下界。

**转点可能在墙外。** 若 $x+x'< A_-+A_++\tau$，改在竖墙反射网内走三段。取 $\iota=\operatorname{sgn}(x'-x)$，零差取一。令
$$
       L=A_-+A_+,\qquad Z=\iota(Y-X),\qquad
                         q=(L-Z)/2,\quad p=(L+Z)/2 .
$$
按横号 $-\iota,\iota,-\iota$ 分别走 $q_1,p,q-q_1$ 的时间。选端列奇偶使 $2m q,2m p$ 为偶整数，$q_1$ 在 $[q/2-\tau/8,q/2+\tau/8]$ 内均匀取 $2m q_1$ 为偶整数的位置。确实 $Z\ge-\tau/4$、$Z\le 2A+5\tau/4$，故 $q\ge7\tau$。两转点均在长排上。由于 $A_\pm=A+O(\tau)$ 且 $A\ge R$，两转点 $|w|$ 至少为 $R/2-O(\tau)>D$，在紧带上有固定余量。三段都在近左墙区域，因为 $X,Y\le 2A+O(\tau)$，总长 $2A+O(\tau)$，故离所有镜像孔有固定余量。

首末斜线由相应端列选择，中段斜线和两个转向排在给定端列后随 $q_1$ 单射变化。故可使三段及转向长排都好。转排从镜面两端夹逼，$|U|\le Cc_2\epsilon+O(1/m)$。沿路累加投影得同样的 $V^*$ 比较。两种路线用 $(\ell-\alpha k)/g\le1$ 并取 $c_2$ 足够小，证明 (4)。

由同列比较和第一排下界，再用 EvenRoutes (3)，所有保留排高度在
$$
                    [-C(\epsilon+a),1+C(\epsilon+a)] .
$$
在使用同列上界以前，先从各自第一排传到各自末排得下界。极短的单段情形也有大量保留排，不需要在同一排内传递。由 EvenRoutes §5，每半每种奇偶性的横步竖差平方和至多 $(1+O(\epsilon)+o(1))m$。

## 4. 物理修补和目标矩形

取
$$
       \lambda=10^5\epsilon,\qquad b_*=1-\lambda,\qquad
      \widehat\sigma=(1-3\lambda)\sigma,\qquad
                        \widehat\ell=m-\widehat\sigma .
$$
减小 $\epsilon_0$ 使 $\lambda<.01$。按 [RowRepair §§2–3](RowRepair.md) 水平修补，长排同时付左右墙，短排居中。$1+O(\epsilon)+o(1)$ 的平方和系数在取小 $\epsilon_0$ 后仍使两半总竖向费用至多 $.91\lambda g$。详细地，按该文 (4) 得 $\sum T_j\le (3/2+O(\epsilon)+o(1))\lambda m g^2$，同段 (5) 的附加项用 $\sum s_j\le C$，不同段 (6) 的 $Cgm^{-.15}$ 改为
$$
                     C g(s_{Q_\nu}+s_{P_{\nu+1}}+e_\nu).
$$
因缝合只比较横号差零或二，EvenRoutes (2) 给出新短排每点的非空竖移区间。外接头 (7) 同理用 $Cg(s_j+1/m)$。这些附加费用合计 $o(\epsilon g)$，故 $3\cdot.59\cdot.51=.9027$ 留有固定余量。

第一项 (2) 中令最终接头的半间隔 $a_*=A$，第二项令 $a_*=R-2\tau$。每半末排放到离近墙约 $2m(T-a_*)$ 的长排，允许有界取整。中间按原次序接各段，空档各补一条短排，首排新的排号为
$$
          P=2m(T-a_*)-2N+O(1)
                  =\begin{cases}
                    (22+o(1))m\tau & (a_*=A),\\
                    (46+o(1))m\tau & (r=\tau,\ a_*=R-2\tau).
                    \end{cases}
$$
故可用 RowRepair §4 的前缀，周期 $4P+20$，高度 $100g\epsilon$ 加 $2j\widehat\sigma$ 的竖漂移。总漂移 $O(\tau g)$，每排至少 $1/(200\tau)$ 个跳步。从前缀到首排用 (4)，取初平移 $104 g\epsilon$ 加外接头费用。两半竖向平移含末端接头合计不超过 $.92\lambda g$。

所需的目标障碍是半宽与半高之和为 $a_*+\tau$ 的中心矩形及其 $c\tau$ 邻域。用目标孔的斜支撑矩形按同心比例伸缩，半宽和半高同时按比例改变。若 $R'\ge R+12r$ 且 $a_*=A$，或 $R'\ge R-\tau/2$ 且 $a_*=R-2\tau$，整个障碍可严格放入孔内。到补集有 $\gtrsim\tau$ 的余量。暂删目标孔的小幅内缩本即足够。在其余情形见 §5。由于 $|R-R'|$ 很小，接头高于矩形半高、也高于目标孔的最高点，均有固定余量。

在暂删区以外的中带按 RowRepair §5 构造。任何可达的端点对在中线同侧，横距至多 $2a_*+O(1/m)\le2A+\tau$。由 (4)，接头高度相容，因为
$$
         b_* g(1+\epsilon)+.92\lambda g \le g-\widehat\sigma .
$$
中带的有向图最大值以及高度 $20g$ 的两个压缩锥只用上述矩形，额外删点不会增加可达对。位移一致为 $O(g)$，各边和墙的长度检查按该文 (10) 以后的论证。这里 $\tau\gg1/m$，保证压缩锥在接头有充分多格步。目标最高势的 $n$ 个标号离目标孔的内缩本有余量，因势的条带误差 $O(1/m)$。故不需补点的情形已得 $D_n^+(E')\le C$，因为 $(1-3\lambda)E>E'$，按 $m$ 的固定参考值比较总得分即可。目标孔和源孔的当前参数差若只来自 $m,\ell$，是 $O(m^{-3})$，故尤其得到 (3)。

## 5. 目标孔稍小时补回角片

只余 $r=\tau,\ R'<R-\tau/2$。置 $l=R-R'>\tau/2$。矩形相对于目标孔的实际支撑矩形改变量 $O(l)$。用目标孔乘以 $1-c_4\tau$ 后的同心缩本作为不必补回的区域（即只保留该区以外的标号），$c_4>0$ 固定充分小。在距四个原斜支撑点 $O(l)$ 以外，矩形及所需的 $c\tau$ 邻域仍在内缩本中。确实由 [CapOpening §3](CapOpening.md)，目标势在内向两坐标上的导数在各角均严格为负，离角有固定余量，因矩形除四角外都在孔内部。

在这四个 $O(l)$ 邻域用 [CapOpening §2](CapOpening.md) 的两相邻格方向闭包。向孔的两步都使目标势减少至少 $c/m$，势下界在内缩本外至少为阈值减 $C\tau$，故每一路在 $O(ml+1)$ 步内进入内缩本，全部额外删点只有 $O(m^2 l^2)$ 个。上述应用不需先固定 $l$，因为导数界在固定邻域一致，$ml\to\infty$。减小 $c_1$ 使闭包互不相遇，仍在中带内。除去这些点完成 §4 后，逐片以共同的向内物理位移 $C_5\sqrt g$ 补回原标号，$C_5$ 固定充分大。闭包性质使跨片边的一次投影非负，二次平方项超过外部 $O(g)$ 位移误差，片内格步和非格邻间距也合格。

依旧选目标孔最高势的 $n$ 个原网标号。原网参照值误差 $O(n)$，片外移动的附加费用 $O(nmg)$，片内为 $O(n m l^2\sqrt g)$。除以 $n$ 即得 (2)。全过程只用目标标号，并未要求源构型的孔边可补。$\square$

## 6. 复核与限制

[整数核对](../certificates/deep_repair.py) 逐一改变二进步长，检验对应斜线号、转排和中间交点排号的单射性，并对三段绕墙路线和两步奇偶调整作整格核对。指数约束以 $(\epsilon,r)=(m^{-e},m^{-v})$ 的三角形顶点检查。水平修补和前缀另用 [row_repair.py](../certificates/row_repair.py)。这些计算不替代大网格证明，尤其不从有限样本推断不存在缺陷。

(2)–(3) 控制的是**降低能量后的得分**。它们不说 $E$ 处有跳，也不说同一批最优点可以沿能量连续变化。分界的渐近位置仍是固定正孔的 $\Theta(R_0(b))$。

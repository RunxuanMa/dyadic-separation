# 不改点数的幂次表上界

[FiniteBridge](FiniteBridge.md) 的对数余量可以在上界方向改成显式幂次。做法是只删掉区间平均横移过大的长排。每个旧连续段各作一次精确表化，保留段内比较的二范数误差，所有旧段之间只支付一次接头总价。这也能在 $R_7$ 附近用上 [SlitCapacity](SlitCapacity.md) 的光滑解析上界。

## 1. 结论

在 [ConeRepair](ConeRepair.md) 的任一固定正紧带，或 [SeventhForce §3](SeventhForce.md) 的带内，$0<c_0\le mg\le C_0$ 固定，$R$ 按当前实际方形面积参数取。设 $0<\gamma<1/6$，$m^{-\gamma}\le\epsilon=o(1)$，$\tau=\epsilon^2\le r\le\epsilon$。若有任一可行构型的亏损
$$
                   d_{\rm score}\le c_*\sqrt m\,(\epsilon r)^{3/2}
$$
（$c_*>0$ 充分小），则
$$
 \boxed{\quad
 E\le \Theta_m(R+30 r)+C\epsilon
       \le \Theta(R+30 r)+C\epsilon .\quad}                       \tag{1}
$$
$\Theta_m$ 表明只用宽度至多 $m$ 的表，见 FiniteBridge。$R$ 可换为 $R(b_{mn})$，因只差 $O(m^{-3})$，下文保留了严格余量。特别地

* 对任意 $\gamma<1/9$，取 $\epsilon=m^{-\gamma},\ r=\epsilon^2$，在 $d_{\rm score}\le c_*m^{(1-9\gamma)/2}$ 时
$$
                    E\le \Theta_m(R)+C m^{-\gamma}\le\Theta(R)+C m^{-\gamma}.                \tag{2}
$$
* 在 $R_7$ 的固定小邻域中，取任意 $\gamma<1/6$ 和 $r=\epsilon=m^{-\gamma}$，在 $d_{\rm score}\le c_*m^{(1-6\gamma)/2}$ 时
$$
                    E\le E_7+C(m^{-\gamma}+(R-R_7)_+) .          \tag{3}
$$
  在这里 $E_7$ 换成邻域上 [SlitCapacity (2)](SlitCapacity.md) 的解析函数 $1+h(R)^2$ 也可把正部项删掉，$h(R)$ 由 $(1+h^2)/(1-h+h^2)=1/(2(T-R))$ 定义。这里不要求该解析函数处处等于 $\Theta$。

## 2. 仅对旧长段作一次筛选

按 ConeRepair §4 和 [DeepRepair §§2–3](DeepRepair.md) 取真实排，使用第二次删排**之前**的输入。两半从首个旧段至末个旧段，原长排数各为
$$
       (T-A-11\tau)m+o(m\tau),\qquad A=R+10r.
$$
各旧段以长排开始结束，长度至少 $c b$，$b=\lceil m^{.22}\rceil$，共有 $O(m^{.04}d_{\rm score})$ 段。按 [EvenRoutes (1)–(2)](EvenRoutes.md)，物理位移为 $g(U,V)$，记 $s_j=\max_i|U_{ji}|$，有 $\sum s_j=O(1)$，端排 $s_j$ 及段间接头误差合计 $O(1/b)$。接头比较适用于同列或相邻一列。$V$ 一致有界，首排 $V\ge-\epsilon$，两半末排在同侧且相距 $\le2A+\tau$ 时的高度和至多 $1+\epsilon$。$R_7$ 附近这些输入的适用性按 SeventhForce §3 第 1、2 项。

令 $a_0=m^{-2/3}$，在每段内，删去某个包含本排的区间上 $s_j$ 平均值超过 $a_0$ 的长排，区间可含任意的长短排。由区间极大不等式，删去 $\le C/a_0=o(m\tau)$ 排。以下短排只用来比较，不列入表。

对每段的保留长排，按原次序连续重编号。对同段任意两个保留点，后者在前者的重编号向内锥中，则后者的高度至多低 $C a_0$。这是 [VerticalWork (7)](VerticalWork.md) 应用于原来两排之间完整的标号，路径留在旧段，$g\sum s_j^2=O(m^{-1})$。在每个保留长排格位取自身和同段内所有能到达它的保留长排格位高度的最大值，得 $P$。有
$$
     0\le P-V\le C a_0,\qquad
        \|\Delta_{\rm 横}P-\Delta_{\rm 横}V\|_2\le C m^{-1/6}
                    \quad\text{逐排}.                            \tag{4}
$$
同段内锥序精确成立。由分离及两墙，实际长排 $\|\Delta V\|_2^2\ge E-O(g^2)$，因而每一保留排 $\|\Delta P\|_2^2\ge E-O(m^{-1/6})$。这一步不按整段最坏横移对所有排作统一修正。

## 3. 旧段间的总价

为比较两相邻非空段的保留末排和保留首排，先将前一末排传到本段的原末排，又从后一段的原首排传到保留首排，同列比较。若两排不同，按 VerticalWork (7)，只需 $C(a_0+s_{\rm 旧端}+g\sum_{\rm 本段}s_j^2)$，因为整个所用区间含一个保留端。跨过删空的旧段，从其旧首排到旧末排按同列比较，平均项改付 $C b^{-1}\sum_{\rm 本段}s_j$。各旧接头可实现所需一次列号差，其余选同列。保留排所用的是 $P$，故再按 (4) 付每段 $O(a_0)$。同样比较两半的第一排和最后一排。全部误差合计至多
$$
 C\left(b^{-1}+g+a_0 m^{.04} d_{\rm score}\right)=o(\epsilon).
$$
确实 $d_{\rm score}\le C\sqrt m\,\epsilon^3$，所以末项 $\le C m^{.54-2/3}\epsilon^3$。

分别给每一段加此前接头的累计误差为常数，即得到整张锥序表。其首排 $\ge-\epsilon-o(\epsilon)$，两表末排同侧近列的和 $\le1+\epsilon+o(\epsilon)$，所以所有值均在 $[-2\epsilon,1+4\epsilon]$。同时加 $2\epsilon$ 再除以 $1+8\epsilon$，则各表在 $[0,1]$，同侧近列的和至多一，能量至少 $E-C\epsilon$。

## 4. 同侧容差和前缀

原有末排只保证到 $2A+\tau$ 的比较。将每张表宽度保留为 $m$，从末排删去 $L=\lceil20rm\rceil+20$ 排。取 $\eta=8/m$，检验 $R+30r$ 处 [SlitTables (2)](SlitTables.md) 的一对末列。只需将二者各移动至多 $L$ 列，达到原有的同侧并将距离降到 $2A+\tau$ 以内。确实先投到所取闭半边的格列，至多各移九列，横距不增。再从两端对移至多 $\lceil20rm\rceil$ 列，达到同列时停止。允许一列的取整误差，因 $m\tau\to\infty$。锥序保证两张新末排的原列值不超过未删末排的移后值。

还须补时间，因为原抽取区间两头留了缓冲。按 [TableThreshold 引理 1](TableThreshold.md) 各加 $P=\lceil20\tau m\rceil$ 排，旧表改为 $u+(1-2u)p$，$u=10\epsilon$。前缀能量至少 $\lfloor m/P\rfloor u^2\to5$，旧表能量只再花 $O(\epsilon)$，两表末排和条件保持。新排数比为
$$
               T-R-30r+9\tau+o(\tau)>T-R-30r .
$$
得到 (1)。有 $O(m^{-3})$ 的半径改变量时，只须在 $L$ 中另留固定一两列即可。当 $r=\tau$ 时，直接检验原来的 $R$。此时只须删去二十个末排作半边投影，再加 $\lceil32\tau m\rceil$ 个前缀，仍用 $u=10\epsilon$，前缀能量下界趋于 $100/32$。余下时间为 $T-R+11\tau+o(\tau)$，从而得 (2)。由 SlitCapacity (1)–(2) 及第七点处严格正的参数导数得到 (3)。$\square$

这只给上侧位置。取实际最优值时，仍需证明相应下侧有好构型并与得分基准比较。没有把 $\Theta_m$ 和 $\Theta$ 的差估计为幂次。

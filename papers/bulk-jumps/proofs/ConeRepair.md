# 用斜向不减的高度修补任意固定正错配

[RowRepair (8)](RowRepair.md) 的 $mg\le .51$ 来自一笔竖向费用。若把**横、竖位移用相同系数缩小**，每条横边要补回一阶于缩小比例的长度。两半所有排相加，这笔费用与能用的竖向余量之比是 $O(mg)$。以下改用两个系数，另加一张沿向内斜步不减的高度表。费用比降为 $o(1)$，对 $mg$ 的任意固定正紧带有效。关键在于先作第二次删排，保证一排上很多微小高度差也不会破坏横向跨度。

## 1. 结论

固定 [MovingSquares](MovingSquares.md) 的正孔面积紧带，$1.28\le E\le1.31$，
$$
    \alpha=\sqrt3/2,\qquad 0<c_0\le mg\le C_0<\infty,\qquad
    g=m-\alpha k,\quad \sigma=Eg^2/2,\quad\ell=m-\sigma .
$$
设源点数为 $j$，目标为 $n$，$R$ 用 $\alpha j/\ell^2$ 的斜向支撑值，$R'$ 用 $\alpha n/m^2$。记 $D_n(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n$，$D_n^+$ 用右迹。

**定理 1**　任给固定 $0<\gamma<1/6$，[DeepRepair (1)–(3)](DeepRepair.md) 在上述网格上仍成立，条件中的 $m^{-1/6}\le\epsilon$ 改为 $m^{-\gamma}\le\epsilon$。即存在 $c_*,\epsilon_0,c_1,C>0$，令
$$
 \begin{gathered}
  m^{-\gamma}\le\epsilon\le\epsilon_0,\quad
    \tau=\epsilon^2\le r\le\epsilon,\quad |R-R'|\le c_1,\qquad
    d_{{\rm cl},j}(E)\le c_*\sqrt m\,(\epsilon r)^{3/2},\\
                  E'=E-5\cdot10^5\epsilon .
 \end{gathered}
$$
则充分大时
$$
 \boxed{\begin{array}{ll}
  R'\ge R+12r &\Longrightarrow D_n^+(E')\le C,\\
  r=\tau&\Longrightarrow D_n^+(E')\le C(1+\sqrt m\,(R-R')_+^2).
 \end{array}}                                                     \tag{1}
$$
第二行在 $R'\ge R-\tau/2$ 时也给 $D_n^+(E')\le C$。特别地对**相同点数**
$$
       d_{\rm cl}(E)\le c_*\sqrt m\,\epsilon^{9/2}
                   \ \Longrightarrow\ D^+(E')\le C .              \tag{2}
$$
常数可依赖固定紧带与 $\gamma$。只需一个可行见证。没有未知最优者的取向、缺陷数或排接触假设。

## 2. 把每个保留排的横移降到小于平方根倒数

先陈述一个只涉及完整排段的引理。每一半以近水平墙为起点，格坐标为 $(i/2,\alpha l)$，长排有 $i=0,2,\dots,2m$，短排 $i=1,3,\dots,2m-1$，竖坐标朝内。原物理位移 $g(U,V)$，令 $s_l=\sup_i|U_{li}|$。所有保留格邻步在原点集内已经分离。每段从长排到长排，中间长短交替且标号完整，排距总和小于 $m$。段的排列按朝内方向递增。

**引理 2**　假定一批这样的旧段满足
$$
 \begin{gathered}
 |V|\le C,\quad \sum_l s_l\le C,\quad \sup_l s_l=o(1),\qquad
 \sum_{\rm horiz}|\Delta V|^2\le C m,\\
 \#\{\text{段}\}=O(m^\zeta),\qquad \zeta<q,\quad
       \sum_{\rm old\ ends} s_l+\sum_{\rm old\ gaps} e_i=o(\epsilon),\\
 V_Q(y)\ge V_P(x)-e_i\qquad(|y-x|\le2),                             \tag{3}
 \end{gathered}
$$
其中 $P$ 为前段末排，$Q$ 为下一段首排，$x,y$ 为半步指标，$e_i\ge0$。选定
$$
    \gamma<p<.22,\qquad q>\max(1/2,\zeta),\qquad p+q<1-2\gamma,\qquad
                    L=\lceil m^p\rceil,\quad a=m^{-q}.
                                                                    \tag{4}
$$
要求 $\gamma,\zeta$ 允许所列参数。$\zeta\le1/2$ 时正是使用 $\gamma<1/6$。另要求每个旧段首末排距至少 $L$。可再删去 $o(m\tau)$ 排，仍得首尾均为长排的完整段，新段数 $O(m^q)$，有
$$
  \max_l s_l\le a,\qquad
       \sum_{\rm new\ ends}s_l+\sum_{\rm new\ gaps} e'_i=o(\epsilon)
                                                                    \tag{5}
$$
及 (3) 的新接头比较。旧首排的任意逐列下界可传给新首排，旧末排的逐列上界可传给新末排，分别只损失一致的 $o(\epsilon)$。此末项假定保留排总数至少 $c m$。

**证明。** 在每段标出 $s_l>a$ 的排，合计 $O(m^q)$。去掉这些排及左右各 $4L$ 排，旧段的首尾也各去掉 $4L$ 排。余段短于 $10L$ 则整段去掉。每个余段再在两头各自前 $L$ 排内选横移最小的长排为新端点，只留其间。总删排数 $O(m^{p+q})=o(m\tau)$，新端排的 $s_l$ 合计 $O(1/L)=o(\epsilon)$。旧段内每个被跨过的非空间隔（从旧首到新首、新末到旧末或新段间）长度至少 $L$。整段消失时也满足此前提。

对同一旧段内两个长排，相距 $d\ge L$，令 $J$ 为其间含端点的排区间，待比较横号从 $x$ 到 $x+z$，$z=0,\pm2$，二者均在列域内。若 $x\le m$，令 $u=(d+z)/2,\ v=(d-z)/2$。依次按 $+,-,+,-$ 走
$$
                    A,\ B,\ u-A,\ v-B
$$
条向内斜边，$A,B$ 独立在 $[.20d,.25d]$、$[.10d,.15d]$ 中均匀取整数。各长短排均有这些列。第一、三段最多向右走 $u\le m$，前两段终点不在起点左侧，最后一段落在给定列。$x>m$ 时反射指标，用 $-z$ 做同一选择。三个转排分别在偏移 $A,A+B,u+B$，各自单点概率 $O(1/d)$。沿一个恒号段由 [RowIslands (8)](RowIslands.md) 的实际斜步不等式
$$
            \Delta V\ge-\frac{\pm\Delta U}{\sqrt3}
                                      -C g|\Delta U|^2
$$
作和。故有统一的端排比较误差
$$
       C\left(s_{\rm first}+s_{\rm last}
                   +d^{-1}\sum_{l\in J}s_l+g\sum_{l\in J}s_l^2\right). \tag{6}
$$
每对端点各选路线即可。

所有被跨过的区间内部不交，端点重数有界。由 (3)，(6) 合计 $o(\epsilon)+O(1/L+g)=o(\epsilon)$。若一次跨过多个旧接头，横号改变放在一个旧接头，其余用同列比较。跨过旧首末排时也只需同列比较。加上原接头误差得 (5) 和两个传递结论。$\square$

## 3. 两个系数

在每个新段内分别作以下构造。对每一点 $(l,i)$，定义 $P_{li}$ 为所有可沿向内斜步到达它的本段格点上的 $V$ 的最大值，含自身。则
$$
        \Delta_{\rm inward}P\ge0,\qquad 0\le P-V\le C a.            \tag{7}
$$
事实上任一祖先可用至多两个恒号段到达。起点在左半时先走向右的全部步，再走左步，右半反过来。因总步数小于 $m$ 不会出界。沿路套用 (6) 前的投影不等式，误差 $O(a+gm a^2)=O(a)$。这里不跨段取最大值。

取 $\lambda=10^5\epsilon<.01$，
$$
      b=1-\lambda,\qquad c=1-2\lambda,\qquad
                   0<\widehat\sigma\le(1-3\lambda)\sigma .
$$
**引理 3**　可在 (4) 中预选一个子区间并于其内选 $q=q(m)$，使在每段的原相对排序上可取新物理位移
$$
   \boxed{\quad \big(cgU_{li}+v_{li},\
          g[cV_{li}+\lambda P_{li}]+s_l^*\big).\quad}              \tag{8}
$$
横向按宽 $m-\widehat\sigma$。逐排竖移 $s_l^*$ 在两半各自从零开始，可再加任意常数。各段之间只放一条新短排。全部横步、斜步及左右墙条件可同时满足。两半竖移增量加四个外接头预留量合计为 $o(\lambda g)$。外接头允许邻排横移模不超过 $\widehat\sigma$。此处外接条件只要求邻接斜步的向内竖移增量不少于各自预留量。

**横步证明。** 记 $H(y)=1-\sqrt{1-y^2}$。单步的原、新竖差（同排）为
$$
        y=g\Delta V,\quad y'=b y+\lambda g\Delta(P-V).
$$
令
$$
        c_i=(cH(y)-H(y'))_+,\quad C_l=\sum_i c_i,\qquad
               W_l=\sum_i H(y),\quad Q_l=\sum_i|\Delta V|^2 .
$$
先看 $H(by)$。由于 $H(y)=y^2/(1+\sqrt{1-y^2})$，有
$$
     H(by)\ge(b^2-C\lambda g^2)H(y)
                           \ge(c-C\lambda g^2)H(y).
$$
关键是 $b^2\ge c$。再由凸性在 $b y$ 处取切线，$|H'(by)|\le C|y|$，得
$$
 \begin{split}
 c_i&\le C\lambda g^2 H(y)+C\lambda g^2 a|\Delta V|,\\
 C_l&\le C\lambda g^2(W_l+a\sqrt{m Q_l}),\\
 \sum_l C_l&\le C\lambda m g^2(g^2+a\sqrt m)=o(\lambda g).
 \end{split}                                                       \tag{9}
$$
末式用两半合计 $O(m)$ 排、$\sum_l Q_l=O(m)$，再用 $mg=O(1)$。长排原跨度给 $W_l\ge\sigma$，且 $W_l\asymp g^2 Q_l$，故 $Q_l\ge c'>0$。于是**每条长排**都有 $C_l=o(\lambda) W_l$。这里 $q>1/2$ 不能只换成 $a=o(1)$。从而
$$
                     cW_l-C_l\ge\widehat\sigma .                  \tag{10}
$$
这一逐排结论独立于 (9) 的总和，允许某排有很多很小的差，或极大的 $Q_l$。

为完整起见给出实际横移。原横步余量 $L_i=g\Delta U+H(y)\ge0$。短排从 $v_0=0$ 开始，每步加 $c_i$，横步合格，距竖墙原有半格余量。长排左右墙余量分别 $L_L=gU_{\rm left}$、$L_R=-\sigma-gU_{\rm right}$，均非负，连同 $\sum L_i$ 合计 $W_l-\sigma$。由 (10) 可从 $cL_L,cL_R,cL_i$ 抽出非负的 $q_L,q_R,q_i$，各不超过对应上限，合计 $(C_l-c\sigma+\widehat\sigma)_+\le C_l$。取
$$
                      v_0=-q_L,\qquad \Delta v_i=c_i-q_i .
$$
两墙均满足，且每步 $c g\Delta U+\Delta v_i\ge-H(y')$。两种排上 $|v_{li}|\le C_l$。

**斜步与接头。** 记 $f_\pm(x)=\sqrt{1-(\pm1/2+x)^2}-\alpha$。原同段斜步满足 $g\Delta V\ge f_\pm(g\Delta U)$。新竖差未计整排平移前至少是 $cg\Delta V$，因为 (7)。在这里的横差下
$$
         f_\pm(cx+z)\le c f_\pm(x)+C|z|+C\lambda x^2
$$
由 $f_\pm(0)=0$ 和有界二阶导数。对每对相邻排取增量
$$
     C(C_l+C_{l+1})+C\lambda g^2(s_l+s_{l+1})^2 .
$$
第一项按 (9) 求和，第二项用 (3)，合计 $o(\lambda g)$。段间 $P$ 不相连，但两端的混合高度与 $bV$ 相差 $O(\lambda a)$。故将前段末排至后段首排的竖移增量取成
$$
 C(C_l+C_{l'})+
         Cg(e'_i+s_l+s_{l'}+\lambda a).
$$
新短排横移零，逐点下方给两个下界、上方给两个上界。由 (5)，任一上下列的原比较适用（半步横号差至多二），所以取足够大的固定 $C$ 后这些区间相交。短排任取中间值，横步已有单位横距。

这里还要处理接头数乘 $a$ 的问题。只由段数 $O(m^q)$ 会给 $O(1)$，不能直接记为小量。作如下预先选择，两半合并计数。固定
$$
             \max(1/2,\zeta)<q_0<q_1<1-2\gamma-p.
$$
在 $[q_0,q_1]$ 内随 $m$ 选 $q$，使
$$
                  a\,\#\{l:s_l>a\}=o(1),\qquad a=m^{-q}.          \tag{11}
$$
事实上以 $da/a$ 积分，分子至多 $\sum s_l\le C$，区间对数长度 $(q_1-q_0)\log m$。引理 2 的所有估计依最坏的 $q_0,q_1$ 仍一致。新段数实际至多旧段数加所标排数，故由 (11) 得 $a$ 乘新段数为 $o(1)$。这保证接头总费用为 $o(\lambda g)$。每个外接头再留 $C(C_l+g s_l+\widehat\sigma)$ 即可，由 (5)、(9) 及 $g=o(\lambda)$ 仍为同一量级。证毕。$\square$

## 4. 接回孔的两端

用 [MovingSquares (4)](MovingSquares.md) 和 [EvenRoutes 定理 1](EvenRoutes.md) 取 [DeepRepair §2](DeepRepair.md) 的实排，$A=R+10r$。这些步骤只用 $mg$ 的固定正紧带。核对 (3) 的输入如下。

* EvenRoutes (1)–(2) 的端点与接头和为 $O(m^{-.22})=o(\epsilon)$，初选段至少 $100\lceil m^{.22}\rceil$ 排，每头至多再内缩 $20\lceil m^{.22}\rceil+O(1)$，故长度足够。段数 $O(m^{.04}d)$ 在 $\epsilon$ 不太小时可能超过 $m^{1/2}$，可按下述分段处理。
* 并未要求 $\epsilon$ 必须趋零。为同时涵盖 $\epsilon$ 较大及 $d$ 较大情形，若 $\epsilon\ge m^{-.12}$，在 (4)、(11) 取 $\gamma'=.12,\ p=.13,\ .55<q_0<q_1<.62$，引理 2 取 $\zeta=.54$。证明仅用它为 $o(m^{q_0})$ 以及总删排 $o(m\tau)$。若 $\epsilon<m^{-.12}$，则 $d\le c_*\sqrt m\,\epsilon^3=O(m^{.14})$，取 $\zeta=.5$ 即可。
* $|V|$ 有界，原平方和界用 MovingSquares (4)。DeepRepair §§2–3 的两端估计 (4) 在任何固定 $mg$ 紧带成立。其坏线计数 (5) 只需先减小 $c_*$，过墙时中段距孔的固定余量来自 $R>2D$。端排几何不要求小错配系数。

引理 2 传递后，新首排 $V\ge-\epsilon-o(\epsilon)$。每半新末排仍在同一组半步列上，同侧列对横距 $\le2A+\tau$ 时 $V_-+V_+\le1+\epsilon+o(\epsilon)$。原长排数减少 $o(m\tau)$，新段间仍只补一条短排。以 [DeepRepair §4](DeepRepair.md) 的 $a_*=A$ 或 $R-2\tau$ 定位末长排，前缀排数仍为 $(22+o(1))m\tau$ 或 $(46+o(1))m\tau$。

取 $\widehat\sigma=(1-3\lambda)\sigma$。按 [RowRepair §4](RowRepair.md) 的二值前缀，每半最大竖移 $\le100g\epsilon+O(m\tau g^2)\le101g\epsilon$，最后一步先选 $\epsilon_0$ 充分小，可依赖 $C_0$。第一条保留排平移取 $105 g\epsilon$ 加外接头余量。由 (7)–(8) 首接头合格。两半平移与外接总计至多 $210 g\epsilon+o(\lambda g)$。中带所需的两端相容性由
$$
   b g(1+\epsilon+o(\epsilon))+O(\lambda g a)
                    +210 g\epsilon+o(\lambda g)<g-\widehat\sigma
$$
保证。这里 $b=1-\lambda$，而 $\widehat\sigma/g=O(g)=o(\epsilon)$。覆盖中带的最大值、两个压缩锥、角片补回及目标势选点完全按 DeepRepair §§4–5。它们只用两端相容性、固定的 $O(g)$ 位移界和 $mg=O(1)$。末排高度在 $[-o(1)-O(\epsilon),1+O(\epsilon)+o(1)]$，由两首排下界传递及末排同列比较得到，故该处中带取值界仍成立。非邻点原距至少 $\sqrt3$。最后 $(1-3\lambda)E>E'$，故得到严格右迹的 (1)–(2)。$\square$

**范围。** 这里没有使用同一 $n$ 的两位最优者能连续相连，也没有把某张表的消失解释为真跳。新构造把一次近似锥序比较乘以小系数再使用，避免直接把整张实排替换成精确表时逐排累积误差。

## 5. 独立检查

* 若把 (8) 的 $P$ 换成 $V$，横步计算变得容易，但斜步上 $\lambda\Delta V$ 可能为负。把 $c$ 换成 $b$，则 $H(by)-bH(y)$ 的量级又回到 $\lambda H(y)$。这两种改动都破坏 (9) 以前的一项估计。
* 只用 $b^2\ge c$ 而省掉 $c_i$ 也不够。若每步原差大小为 $m^{-1/2}$、扰动在反方向，为原差的 $.02\lambda$ 倍，新旧平方比为 $(1-1.02\lambda)^2$。小 $\lambda$ 时它小于 $c$，却大于实际目标 $1-3\lambda$。这是逐行估计的压力测试，不假定此排属于最优者。
* [cone_repair.py](../certificates/cone_repair.py) 对转排概率和两腿路线作有限枚举，对有符号高度差和相反方向修正做有理数检验，包括上面的反向扰动。另见 [deep_repair.py](../certificates/deep_repair.py)、[row_repair.py](../certificates/row_repair.py) 的原接头及前缀检查。

# 斜切点完整矩形上的全部大流量排

[LevelWork](LevelWork.md) 在大量标号线上得到了小功，但其余排甚至可能承载全部切向压力。这里在离孔约 $m^{-1/4}$ 的尺度消去**所有排**的例外，条件是一个局部工作矩形有完整标号。使用 [CyclicCone](CyclicCone.md) 的平均高度、实际平衡及压力大小的两种不同计费方式。结果在缺陷以外的完整矩形使用，没有假定真实最优者在所有切点自动给出这种矩形。

## 1. 尺度和结论

取 [TangentPaths §1](TangentPaths.md) 的四个斜切点之一，假设和实际平衡同该文，包括 $d=O(1)$ 及 $M/Y\le C m^{-1/6+1/200}$，$Y>0$。在切向 $x$、外法向 $y$ 坐标内取
$$
  r=m^{-z},\quad 1/6\le z\le1/4,\quad R=mr,\qquad
  A=C_0/(mr^2),\qquad Z=C_0Y m^{-2z-1/6+1/200} .
$$
工作矩形取切向半宽 $6R$，排数至多 $R$，上下可留定宽缓冲。它及缓冲在 $|x|\le C R,\ c R\le y\le C R$ 内，坐标为物理长度，$c>0$ 固定。假设在矩形及缓冲内 [RecordWork §2](RecordWork.md) 的标号全是干净的。横向原点可平移。令 $C_0$ 充分大，使位移分量至多 $A$，横截线法向截力及局部体力模之和各至多 $Z$，竖截线切向流量至多 $C_0Y$。这些由 [TangentCuts (1)](TangentCuts.md) 及该文两条预备界给出。

按向右取水平接触 $d_e=(a_e,b_e)$，流量 $q_e=l_e a_e$。令 $q_j^*$ 是一排在 $[-5R,5R]$ 上所有水平接触流量的最大值，无接触时为零。称 $q_j^*>m^{1/100}Z$ 的排为标记排。核心为 $|x|\le R$。矩形和横步的归属可按参考标号，边界容许固定格数的调整。

**定理 1**　全部标记排在 $[-5R,5R]$ 上均连续接触，而且
$$
 \boxed{\qquad
       \sum_{\substack{\text{标记排}\\\text{核心横步}}}l_e b_e^2
                         \le C m^{-1-1/200}Y .\qquad}             \tag{1}
$$
若在两侧切口和上下排间切口按 TangentPaths 分解全部切向流量，则还成立
$$
 \boxed{\qquad
       \int\min\!\left\{g,\sum_{\text{路径上的核心横步}}b_e^2\right\}
                       \,d\mathfrak p\le C m^{-1-1/200}Y .
       \qquad}                                                     \tag{2}
$$
这里 $d\mathfrak p$ 为路径流量。可在 $2R$ 到 $3R$ 间选两端，体力源汇也计入路径。上、下切口选在相邻的名义排中点，实际通过它们的只有斜步。式 (2) 允许换排，也允许走到内部源汇。$g\asymp1/m$。对非标记排未给出不截断的 (1)。

## 2. 一阶变差的准备

每排沿水平平衡相加，缺接触的横步记流量零。水平流量的总变差至多 $C Z$，因为向两侧相邻排的斜边荷载各由一条截线控制，$|d_y|\ge1/2$。因此标记排的水平流量处处在 $[q_j^*/2,q_j^*]$，并有
$$
             \sum_{\rm 标记}q_j^*\le C Y,\qquad
             N:=\#\{\text{标记排}\}\le C Y m^{-.01}/Z .           \tag{3}
$$
第一式用共同竖截线。

记 $a_j^0=\sup|U_j|$，注意与水平步分量 $a_e$ 区分。用 CyclicCone 的 $t_j$，对工作矩形有
$$
 \begin{gathered}
    t_j\le C/m+T_j,\qquad T_j\ge0,\qquad
           \sum T_j\le T_*=C m^{-1+3z+.005},\\
    \sum (a_j^0)^2\le C A,\qquad
             \sum t_j\le C(r+T_*) .                              \tag{4}
 \end{gathered}
$$
事实上 $t_j$ 至多为 $2a_j^0$ 加上负横移增量模之和的两倍。后者由横步位移差平方和控制。用 [LevelWork (5)](LevelWork.md) 和 RecordWork (5)，包括向固定余量处延长时遇盘的那些排，得到 (4)。此处只在**矩形内**要求没有例外。

按 $|x|\le R/2$ 上的横移平均取 $c_j$，有
$$
                         \sum |c_{j+1}-c_j|\le C A .              \tag{5}
$$
将两种斜步的 $s\Delta V+\varepsilon\Delta U\ge-C(a_j^0+a_{j+1}^0)^2$ 分别取平均，与相邻排平均的偏差至多 $C A/R$。用两种符号控制绝对值，竖移平均望远镜相消，用 (4) 得证。

## 3. 平均高度的延拓

在证明 (1) 时用嵌套横段。取 $1\le u<u'\le4$，$u'-u$ 有固定正下界。记 $K_j$ 为标记排在 $|x|\le u'R$ 上的 $\sum b_e^2$，多取整端边。则 $|U-c_j|\le K_j$ 于此段内，因为水平接触上 $-\Delta U=b_e^2/(1+a_e)$。以下先将排分成固定多段，每段排数不超过 $(u'-u)R/100$。使得对 $|x|\le (u+u')R/2$ 的点可以在同段走所有斜线，选取 [MarkedWork §2](MarkedWork.md) 的两套公共列区间，留出横移平均的缓冲，所有用到的点均在 $|x|<u'R$ 内。此处的横移平均指下面的长度 $2L+1$，与 (5) 的平均分开。

令
$$
  L=\lceil m^{.38}\rceil,\qquad D=\lceil m^{.10}\rceil,\qquad
  \rho=L A^2+DA/L,\qquad \lambda=m^{-.26}Y .
$$
把标记排再分成 $q_j^*>\lambda$ 和 $q_j^*\le\lambda$ 两种，分别称为重载排和轻载排，未标记的排不属任何一种。重载排至多 $C m^{.26}$ 条。

用 CyclicCone (2)–(3)，$k_j=K_j$，$V^*=V+c_*\bar V,\ U^*=U+c_*\bar U$。对同段的标记点 $P\preceq P'$（两斜标号均不减），可取从零开始的非减排常数 $S_j$，使
$$
 \begin{split}
             V^*(P)+S_j&\le V^*(P')+S_{j'}+E(P),\\
      E(P)&=\begin{cases}0&\text{重载排},\\ C e_j(x)&\text{轻载排},\end{cases}\\
      \sum_{\rm 段}(S_{\rm last}-S_{\rm first})
        &\le C\left(A+T_*/D+N/m+
                     \sum_{\rm 标记}K_j+m^{.26}\rho\right).       \tag{6}
 \end{split}
$$
这里比较点仅需覆盖内区 $|x|\le (u+u')R/2$ 和定宽缓冲。具体作法如下。

* 邻排间收取 (5) 的该差、相邻两排的 $(a_j^0)^2+T_j/D$，以及标记时的 $K_j+1/m$，重载排还付 $\rho$，各乘充分大的常数。若只一排，无需收取。用 CyclicCone 证明中 $h>D$ 的平均 $h^{-1}\sum t_i$，及 $h\le D$ 的 $L^{-1}\sum t_i$，分别代入 (4)，均至多 $C/m+D^{-1}\sum T_i$。所以不用在每个未标记排付 $1/(mD)$。短程的 $e_j(x)$ 按原式保留，仍有
$$
                        \sum_{j,x} e_j(x)^2\le C \rho D(r+T_*).
                                                                    \tag{7}
$$
* 同一 $S$ 还可令两套表在固定列上随 $j$ 非减。表值为
$$
       H^q=V^*+S_j-\widetilde U/s,\qquad
       H^p=V^*+S_j+\widetilde U/s,\qquad
       \widetilde U=\begin{cases}
          0&\text{标记排},\\
          U^*-(1+c_*)c_j&\text{其他排}.
       \end{cases}
$$
因为每个平移后的斜步均满足同一投影不等式，减均值的代价由 (5) 支付，标记点再改成零只付 $(1+c_*)K_j$。

对内区标记点 $P$ 取值 $t_P=V^*(P)+S_j-E(P)$。沿用 MarkedWork (6) 的 $T_k$，定义
$$
 W(q,p)=\max\left\{-C_1 A,\ \max_P
        \min\{t_P,T_{q_P}H_j^q(q),T_{p_P}H_j^p(p)\}\right\}.
$$
将 $W$ 截至 $[S_j-C_1 A,S_j+C_1 A]$ 后减去 $S_j$ 得 $H$，其中 $C_1>1+c_*$。两表的固定列单调性保证向上斜步 $\Delta H\ge-\Delta S$。每个内区标记点有
$$
                   V^*(P)-E(P)\le H(P)\le V^*(P).              \tag{8}
$$
下界用自身。对 $P'$ 求上界时，所有 $P\preceq P'$ 由 (6) 直接给出。其余至少有一个列号大于对应的当前列号，故对应检验取最小值，至多为当前标记值。截断包含 $V^*+S_j$。注意 (8) 允许单点误差，左端付 $E(P)$ 已足够。

对每个实际水平接触，$\omega=\Delta H$。无论是否标记，均有
$$
                      b_e\omega\ge c\omega^2-C A^2/L^2 .         \tag{9}
$$
事实上 (7) 式的单侧控制见 MarkedWork §3，对两套输入的横差，未平均的部分为 $b_e$ 或 $b_e\pm(1-a_e)/s$，平均的附加量至多 $C A/L$。所以当 $|\omega|>2C A/L$ 时，同号的 $b_e$ 有模至少 $c|\omega|$。异号时还必有 $|b_e|\le C' A/L$。这就给 (9)，无需水平标号步都接触。

## 4. 平衡和吸收

按段取光滑 $\chi=\psi^2$，只依赖实际横坐标，支撑在上述内区，等于一于 $|x|\le uR$ 及必要的定宽缓冲，前两阶导数上界 $C/R,C/R^2$。以
$$
                         (-\chi' V H,\ \chi H)
$$
测试实际平衡。体力和每段上下口费用合计 $O(AZ)$；横段划分的数目有固定上界。斜向接触除 $\overline\chi b_e\Delta H$ 外的代价至多 $C A/R$ 乘荷载，荷载和至多 $C R Z$。其主项负部用逐排 $C Z\,\Delta S$。这里和下文直线上的上划线如 $\overline\chi$ 指边的两端平均。

水平接触上用 $V$ 的**原值**，所以 $\Delta V=b_e$。按 [RecordWork §4](RecordWork.md) 的乘积恒等式，主项 $\overline\chi b_e\omega$ 之外，剩余项绝对值合计至多
$$
        (c/2)\overline\chi\,\omega^2+
                       C A^2/R^2+C A b_e^2/R .
$$
具体地 $-a_e\overline{\chi'}\,\overline V\,\omega$ 用平方吸收，$\overline H b_e(\Delta\chi-a_e\overline{\chi'})$ 用 $C A |b_e|/R^2$，$-a_e\overline{VH}\Delta\chi'$ 用 $C A^2/R^2$。水平接触的荷载和至多 $C R Y$，平方功至多 $C R Z$，后者只用截力积分。由 (6)、(9) 得到
$$
   \sum_{\text{内核横接触}}l_e\omega^2
       \le C Z\left(A+T_*/D+N/m+\sum_{\rm 标记}K_j+m^{.26}\rho\right)
                                  + C R Y A^2/L^2 .               \tag{10}
$$
这里内核为 $|x|\le uR$。在标记排用 (8) 和 $|\Delta\bar V|\le C A/L$ 换回 $b_e$，重载排没有 $E(P)$ 项，轻载排的 $l_e\le C\lambda$。记内核标记排实际平方功为 $\mathcal H(u)$。由 (7) 和 (10)，
$$
 \begin{split}
    \mathcal H(u)\le C\big[
         Z(A+T_*/D+N/m+m^{.26}\rho)
       +R Y A^2/L^2+\lambda\rho D(r+T_*)\big]
                      +C m^{-.01}\mathcal H(u') .                \tag{11}
 \end{split}
$$
末项用 $q_j^*/2\le l_e$ 和 $Z\le m^{-.01}q_j^*$。需要整条标记排保持承载，这一步不能用单个横步的荷载代替。

将方括号各项除以 $Y$，从左到右的指数上界为
$$
    -1-1/6+.005,\quad -1-1/6+.010+1/4-.10,\quad
    -1-.01,\quad -1-1/6+.005+.26+.38-1+2/4,\quad
     -1+3/4-.76,\quad -.26-.62+.10-.245 .
$$
第四项列出 $LA^2$ 的费用，$DA/L$ 的上界为 $-1-1/6+.005+.26+.10-.38$。末项把两部分相乘展开，在 $z=1/4$ 都最大。各指数均严格小于 $-1-1/200$。在 $[1,4]$ 上等分为 70 段迭代 (11)，最外 $\mathcal H(4)\le C A Y$，用 (3) 和 $\sum b_e^2\le4A$，后式由横移单调。得到 (1)。

## 5. 按路径截断

对未标记排使用 [LevelWork §§2–4](LevelWork.md)，在本矩形两套投影权均取一，无需删斜线。以下列出本地使用时的细节。取 $h_j$ 为 $a_j^0$ 在排号上的区间最大函数。令 $\lambda_0=m^{-1+z/2-.01}$，则 $h_j>\lambda_0$ 的排数至多 $C m^{5z/2+.015}$，由 LevelWork (5) 的弱型估计，$\lambda_0\gg1/m$。只在段内取区间也足够。采用 §3 中固定多个短排段的划分，有侧向缓冲，使用同一两套公共列区间。用 $S_{j+1}-S_j=C(a_j^0+a_{j+1}^0)^2$，同列的两投影单调。任意可比点对用 CyclicCone (1)，转向代价至多 $C h_j$，首末误差至多 $C(h_j+h_{j'})$。按 LevelWork (7) 逐高度延拓，得到对所有点 $|H-V|\le C h_j$，横步满足 $b_e\Delta H\ge c|\Delta H|^2$。也可用该文原来的三段比较。按 §4 的平衡测试，得到
$$
       \sum_{\substack{\text{核心横接触}\\ h_j\le\lambda_0}}
                 l_e b_e^2
               \le C(AZ+Y A^2/R+ RY\lambda_0^2)
                           \le C m^{-1-.02}Y .
$$
每条未标记排在左切口至多流入 $m^{.01}Z$，其余进入该排的路径由相邻两条截线的 $O(Z)$ 斜力及局部体力支付。故进入任一 $h_j>\lambda_0$ 的未标记排的路径总量至多
$$
          C m^{5z/2+.025}Z
                  \le C m^{1/8+.025-1/6+.005}Y .
$$
把这部分按 $g$ 截断，其余横步按流量积分，用 $q_e\le l_e$ 及 (1)，得 (2)。$\square$

**边界和核对。** [cyclic_cone.py](../certificates/cyclic_cone.py) 使用有理数在尺度区间的两端展开 (11)。本篇允许所有实际非负平衡，包括有得分体力者。切向仅指斜切点附近的局部坐标，不是原方形的密墙方向。式 (2) 只在这块矩形的路径上成立，没有把全局得分下降替换成这里的一个功。特别是仍需处理例外盘、离孔更近的尺度，以及这个功与反压力积分之间的联系。

# 两条固定格排之间，三排共同重排的精确最小横宽

这是检验 [WallSaturation](WallSaturation.md) 的零起始竖力情形。要在墙端启动一条向负横移弯曲的长排，简单地把上下两排都取平直并不合适。第一列有一次提高得分的有限移动。下面给出修正后的精确极值构型。它在靠墙的第一步**向右上方**借力，从第二步起改为向左斜撑。

只在这里规定的有限带中比较，允许全部三排的任意多点同时动，保留格位邻域、墙和两排外部数据。间距为一，使用物理长度。本文不使用得分和力，后续分别在 [ChannelScore](ChannelScore.md) 和 [ChannelForce](ChannelForce.md) 检查。

## 1. 定理和显式解

记 $s=\sqrt3,\ \alpha=s/2$，在零附近置
$$
    F(a)=\sqrt{1-(1/2-a)^2}-\alpha,\qquad
    \psi(d)=1-\sqrt{1-d^2}.
$$
固定任意 $K\ge 4$。取 $N\ge4$，$h>0$ 且 $Nh\le\epsilon_K$，下文总取 $\epsilon_K$ 充分小。$h$ 是两半格网额外拉开的高度。外部两排为
$$
         (i,-2\alpha),\qquad (i,2\alpha+h),\qquad 0\le i\le N+1.
$$
在 $x\ge0$ 取三排
$$
 \begin{array}{rlll}
        M_i&=(i-a_i,y_i),                  &0\le i\le N,\\
        B_j&=(j-1/2-b_j^-, -\alpha+z_j^-), &1\le j\le N+1,\\
        T_j&=(j-1/2-b_j^+, \alpha+h-z_j^+),&1\le j\le N+1.
 \end{array}                                                       \tag{1}
$$
$a,y,b^\pm,z^\pm$ 各自绝对值至多 $Kh$。全部点对须分离至少一。一个端点的定向约束只取 $a_0\le0$，对 $M_N$ 不预设高度或接触。$B_{N+1},T_{N+1}$ 在此定理也能动。

令
$$
   C_0(a)=C_1(a)=F(-a),\qquad C_i(a)=F(a)\quad (i\ge2).
$$
从 $A_0=0$ 开始逐步确定
$$
 \boxed{\quad A_{i+1}=A_i+
    \psi\big(h-C_i(A_i)-C_{i+1}(A_{i+1})\big),\quad 0\le i<N .\quad} \tag{2}
$$
取 $A_i<A_{i+1}<A_i+2h^2$ 的解。它存在且唯一，因为 $A_i\le 2ih^2$，括号内在 $.9h$ 与 $1.1h$ 之间，右端对 $A_{i+1}$ 的导数为 $O(h)$，两端异号。

**定理 1。** 在 (1) 的所有可行构型上 $a_N\le A_N$。取等时 $a_i=A_i$ 对每个 $i$ 成立。至多关于 $y=h/2$ 作一次反射，必有
$$
   y_i=
     \begin{cases} C_i(A_i)& i\text{ 偶},\\
              h-C_i(A_i)& i\text{ 奇},
     \end{cases}
 \qquad
 \begin{array}{ll}
  b_j^-=z_j^-=0 & j=1\text{ 或 }j\le N\text{ 为偶数},\\
  b_j^+=z_j^+=0 & j=2\text{ 或 }3\le j\le N\text{ 为奇数}.
 \end{array}                                                       \tag{3}
$$
而且 (3) 可以实现。令 $b_*>0$ 满足 $F(b_*)=h/2$，把
$$
                b_1^+=b_*,\qquad z_1^+=h/2                       \tag{4}
$$
代入，其他未指定的 $b,z$ 都取零。也就是说 $T_1$ 同时接触 $M_0$ 和上方第零列的外部点。它不必接触 $M_1$。不要求所有取等构型都满足 (4)。

**推论 2（固定邻域）。** 存在绝对 $\eta,\epsilon>0$，可把上述 $Kh$ 换成与 $N,h$ 无关的 $\eta$，只需 $Nh\le\epsilon$。结论仍是 (2)–(4)。

事实上只需处理 $a_N\ge A_N>0$。设 $M$ 为 $h$ 及式 (1) 中所有偏移绝对值的最大值，先不计 $j=N+1$。由下节 (5)，若 $a_i\ge0$ 用左斜式，若 $a_i<0$ 用右斜式，得两侧都有
$$
                    Y_i\ge |a_i|/s-C M^2 .
$$
在 $i=0$ 用右侧，$i=N$ 用左侧。故 $|a_i|+|y_i|\le C(h+M^2)$。对 $j\le N$ 由涉及第 $j$ 个侧排点的左右两个斜式相加，$b_j$ 的一次项相消，因而 $2z_j\le C(h+M^2)$。由 $z_j\ge F(|b_j|)$ 得 $M\le C_*(h+M^2)$。取 $\eta$ 小于 $1/(2C_*)$ 即可用定理，$K$ 取 $\max(4,2C_*)$。最后两个侧排点只需从比较中删去，定理的上界和等号证明根本不用它们，因为 $i\ge2$ 时只用左斜约束。$\square$


## 2. 分离条件及取等构型的检验

对每一侧单独写 $b,z$，下侧用 $Y_i=y_i$，上侧用 $Y_i=h-y_i$。分离给
$$
 \begin{split}
  z_j&\ge F(|b_j|),\qquad b_{j+1}-b_j\le\psi(z_{j+1}-z_j),\\
  Y_i&\ge z_i+F(a_i-b_i)                    && (1\le i\le N),\\
  Y_i&\ge z_{i+1}+F(b_{i+1}-a_i)            && (0\le i\le N),\\
  a_{i+1}-a_i&\le\psi(y_{i+1}-y_i)          && (0\le i<N).
 \end{split}                                                       \tag{5}
$$
首项用两外邻点。在这个邻域，(5) 和 $a_0\le0$ 也充分，原格非邻点原距至少 $\sqrt3$。

验证所给构型。中排横步处处取等。对 $i\ge2$，$A_i>0$ 使左斜约束更紧，所触一侧按 (3) 取等。$i=0$ 处 $M_0$ 与 $B_1,T_1$ 相接。$M_1$ 上方的右斜约束取等，左斜约束严格成立，因为
$$
                  h/2+F(A_1-b_*)<F(-A_1).                        \tag{6}
$$
核对系数。$F(a)=a/s-4a^2/(3s)+O(a^3)$，$A_1=h^2/2+O(h^3)$，$b_*=sh/2+O(h^2)$。用 $h/2=F(b_*)$，(6) 右减左为 $h^2/s+O(h^3)$。其他斜约束以及 $T_1 T_2$ 的水平分离均有余量，位移有界。故确能取等。

## 3. 若要越过单排上界，费用至多从前两步借到

所有常数允许依赖 $K$，与 $N$ 无关。在实际变量的范围上 $c\le F'\le C$，$|F''|\le C$，$|\psi'(z)|\le C h$。记
$$
 \begin{split}
  e_i&=\psi(y_{i+1}-y_i)-(a_{i+1}-a_i)\ge0,\\
  H_i&=h-C_i(a_i)-C_{i+1}(a_{i+1}),\qquad
       r_i=H_i-|y_{i+1}-y_i|,\\
  d_i^\sigma&=Y_i^\sigma-C_i(a_i)\quad(\sigma=-,+),\qquad
       D_i=\sum_\sigma(-d_i^\sigma)_+ .
 \end{split}
$$
$r_i$ 是较小的一组异侧和
$d_i^-+d_{i+1}^+,\ d_i^++d_{i+1}^-$。此处上标 $\pm$ 都是侧别。**不假设** $r_i$ 非负。

只须考虑 $a_N\ge A_N$。由 $a_0\le0$ 和 $a_{i+1}-a_i\le C_Kh^2$，从两端相向读得
$$
         |a_i|\le C_K Nh^2,\qquad |C_i(a_i)|\le h/100 .
$$
为第二式取小 $\epsilon_K$。由 (5) 有 $D_i\le C h^2$。确实在 $i\ge2$ 用左斜约束，若 $b_i\le0$ 或 $0\le b_i\le a_i$，则 $F(|b_i|)+F(a_i-b_i)\ge F(a_i)$，分别用单调和凹性。对余下情形有
$$
 \begin{split}
  d_i^\sigma<0 \ &\Longrightarrow\
      b_i>a_i,\quad b_i>0,\qquad
   -d_i^\sigma\le C h(b_i-a_i),\quad
         |z_i-F(a_i)|\le C(b_i-a_i).                             \tag{7}
 \end{split}
$$
这是把 $F(b_i)+F(a_i-b_i)-F(a_i)$ 从 $b_i=a_i$ 积分，导数为 $O(h)$。在 $i=0,1$ 则用右斜约束，得
$$
  d_i^\sigma<0 \ \Longrightarrow\ b_{i+1}<0,\qquad
       -d_i^\sigma\le C h|b_{i+1}|,\quad z_{i+1}\le C|b_{i+1}|.   \tag{8}
$$
同样是从 $b_{i+1}=0$ 积分。因此 $-.02h\le y_i\le1.02h$。

下面证明
$$
      \boxed{\quad
       \sum_{i=0}^N D_i
           \le C h\left(-a_0+\sum_{i<N} \{ e_i+(r_i)_+\}\right).
                \quad}                                            \tag{9}
$$
首先在 (7) 取 $j=i-2$，用 $M_j$ 的同侧右斜约束，写
$$
   B=b_{i-1}-a_j,\qquad
   Q=(d_j^\sigma)_++(C_j(a_j)-F(a_j))_+ .
$$
于是
$$
   z_{i-1}+F(B)\le F(a_j)+Q,\qquad
   B_+\le C Q,\qquad
   |z_{i-1}-F(a_j)|\le C(Q+|B|).
$$
第二式在 $B>0$ 时用 $z_{i-1}\ge F(|b_{i-1}|)\ge F(b_{i-1})\ge F(a_j)$，第三式下界同理。由 (5) 的两侧排横步，令 $d=b_i-a_i>0$，有
$$
     d\le B+a_j-a_i+
            C h\,(Q+|B|+|a_i-a_j|+d) .
$$
将 $d$ 吸回，保留 $B$ 和 $a_j-a_i$ 的符号，再用 $a_j-a_i\le e_j+e_{j+1}$，得
$$
          d\le C(Q+e_j+e_{j+1}).                                 \tag{10}
$$
$Q$ 的第二项只在 $j=0,1$ 需要，至多 $C(-a_0+e_0)$。

在 (8) 取 $j=i+2\le N$，$Q=(d_j^\sigma)_+$。用 $M_j$ 的同侧左邻，因 $C_j=F$ 有
$$
 z_j+F(a_j-b_j)\le F(a_j)+Q,\qquad
        (-b_j)_+\le C Q,\qquad z_j\le C(Q+|b_j|) .
$$
由 $b_j-b_{i+1}\le C h |z_j-z_{i+1}|$ 及 (8)，
$$
           |b_{i+1}|\le-b_j+C h(Q+|b_j|+|b_{i+1}|)\le
                                  C Q+C h |b_{i+1}| .             \tag{11}
$$
这两处用的是实际短排上相邻的两点，不能把 (5) 的横步不等式倒过来用。

在 $i,j$ 之间的两步中，若有 $r_\ell\ge h/10$，则 $-d_i^\sigma\le C h^2\le C' h(r_\ell)_+$ 已足够。否则两步都纵移超过 $.87h$，由 $y$ 的范围，必须一上一下。$d_i^\sigma<0$ 使 $i$ 靠近 $\sigma$ 侧，故 $j$ 也靠近它。于是 $r_\ell$ 在碰 $j$ 的那一步恰为 $d_j^\sigma$ 加中间点另一侧的 $d$。所以
$$
                 (d_j^\sigma)_+\le (r_\ell)_++D_{(i+j)/2}.
$$
代回 (7)–(8)、(10)–(11) 并求和。同一步只在固定个数的两步区间内。得到 (9) 的右端另加 $Ch\sum D_i$，吸收即证。

## 4. 精确比较和等号

记 $\delta_i=a_i-A_i$。由 (2) 和 $e_i,r_i$ 的定义，逐步用差商得
$$
     (1+O(h))\delta_{i+1}
        =(1+O(h))\delta_i-e_i-w_i r_i,\qquad
                            c h\le w_i\le C h .                    \tag{12}
$$
确实 $w_i$ 是 $\psi$ 在 $H_i$ 与 $|y_{i+1}-y_i|$ 之间的差商，两数非负，$H_i\ge.98h$，另一数即使为零也有下界。再比较 $\psi(H_i)$ 与在 $A_i,A_{i+1}$ 处的相应表达式，两个变量的系数都为 $O(h)$。这些系数只在 $\delta$ 两项上。

迭代 (12) 的全部乘积介于固定正常数之间，因为 $Nh$ 有界。$\delta_N\ge0,\ \delta_0=a_0\le0$ 给
$$
   -a_0+\sum e_i+h\sum(r_i)_+
               \le C h\sum(-r_i)_+\le 2C h\sum D_i .
$$
应用 (9)，取 $h$ 足够小，左边各项全为零。故 $D_i=0$，所有 $r_i=0$，再代回 (12) 得 $\delta_i=0$。每一步两端分别用满相反两侧高度，两个极端不能重合，于是只有 (3) 中的次序及反射次序。

最后检查侧排取等条件。$i=0,1$ 所触侧的 $d_i^\sigma=0$。此时 (11) 的推导仍适用于 $b_{i+1}<0$，因 $z_{i+1}\le C|b_{i+1}|$，而 $Q=0$ 排除这一情形。$b_{i+1}>0$ 则 (5) 直接给严格不等式。因此 $b_{i+1}=z_{i+1}=0$。对 $i\ge2$ 所触侧，$b_i<0$ 时分离不许，$0<b_i<a_i$ 时用严格凹性也不许。若 $b_i\ge a_i$，(7) 中的 $z_i$ 界仍成立，$d=b_i-a_i\ge0$。重读 (10) 的前一行，$Q=0,\ B\le0$，而 $a_{i-2}<a_i$，右侧移去 $Chd$ 后严格负，矛盾。故 $b_i=z_i=0$。$\square$

**量词。** 对每个固定 $K$，先取 $\epsilon_K$。可令 $N\to\infty$ 且 $Nh$ 是一个固定正数。条件 $Nh$ 小只用于这个局部例子，不是对真实深窗全部网格的限制。定理不规定其他两排途中的非承力格位，也没有仅凭宽度极值推出距离和极值。

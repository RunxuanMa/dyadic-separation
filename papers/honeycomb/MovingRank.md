# 跟着整翼竖力的名次，传递一条斜线上的零前缀

一条右上行直线可以不断收到新的竖力。光看它的总力处处为正，无法知道有没有同一段名次从头走到尾。本篇把 [RankTails](../bulk-jumps/proofs/RankTails.md) 的有号累计量接到随位置变化的名次上。这里要求线上标记夹在两侧迹之间，见下文 (1)。在 [ThroughLines](ThroughLines.md) 的条件 (C) 下具备这一性质。无需限制实际轨道数、交点数或截力的奇异部分。

## 1. 局部命题

在开带的一翼，令上行的 $A$ 线 $L$ 向右，沿线欧氏长度为 $\ell$。另一条斜轴为 $B$。把 $L$ 作为局部横轴，逆时针转直角为局部法向。局部负侧为物理右侧。以下 $C=U_A^-$，$s=\sqrt3,\ \alpha=s/2$。先在一个内紧段工作，位移有共同界 $B_0$。$\lambda$ 是**横过 $L$** 的法向截力，$M_-,M_+$ 是 [UnequalCuts §2](../bulk-jumps/proofs/UnequalCuts.md) 的两侧有号截力。局部正号斜步沿物理 $B$，负号斜步沿物理 $-H$。$\Lambda_w$ 是本翼沿物理水平截面的竖力，按 $w=(y-1/2)/s$ 标号。假设
$$
  z\in [C,U_A^+]\quad\gamma_\ell\text{ 几乎处处},\qquad
             X_B^-=0\quad\text{在每个交叉点的下臂}.              \tag{1}
$$
首项对几乎处处的 $\ell$ 要求。$B$ 下臂的零值按 [OuterTransfer](../bulk-jumps/proofs/OuterTransfer.md) 的方向读取。没有下臂时自动成立。

令
$$
 R(\ell)=\alpha^{-1}\Lambda_w((x_L(w),\infty)),\qquad
 c(\ell)=\|\gamma_\ell\| .
$$
$R$ 是在这条斜线严格右侧的竖力，换算成轴力单位。定义累计量
$$
  F(\ell)=Z(\ell,c(\ell)),\qquad
  r_0=\min\{c(\ell),(r-R(\ell))_+\},\qquad
  E(\ell,r)= Z(\ell,r_0)-s C(\ell)r_0 .                            \tag{2}
$$
$Z$ 取 [OrderedMarks (1)–(4)](../bulk-jumps/proofs/OrderedMarks.md)，物理从右向左。$r$ 是整条水平截面的名次。$E$ 是非负非减的名次函数，斜率至多 $2sB_0$。这里先用普通点代表，端值用单侧极限。

**定理 1（零前缀）。** $a<b$ 为内段上的两点。若 $E(a+,r_*)=0$，则 $E(b-,r_*)=0$。中途两侧极限也为零。特别是
$$
             E(b-,R(a+))=0.                                       \tag{3}
$$
命题可沿内紧段耗尽。把平面转半周，适用于原 $A$ 线上从上往下的 $Y_A^+$，此时名次从物理左侧起算。对 $B$ 上行先作左右反射。

## 2. 右侧总力的导数与交叉点

沿本线有
$$
            s\,D R=-(\lambda+M_-),\qquad
            s\,D c=M_--M_+ .                                     \tag{4}
$$
第二式是轴向平衡。第一式可对与 $L$ 平行、向右移小量的线先作竖平衡。两种穿过该线的臂，$B$ 的竖分力等于其本地正法向分力，水平臂不带竖分力。故从右侧流出的物理竖力是局部法向截力与有号截力之和的一半。横截面按高度从下往上，交界线按弧长读。两端水平截口与斜边围出的右侧区，其余边可在无力区关闭。先在普通平行线用平滑近似的示性函数测试，向本线趋近取弱迹，右侧开射线的质量用有界收敛，得到第一式。法向截力的弱连续性及有号截力的右侧极限见 [LinePower (4)](../bulk-jumps/proofs/LinePower.md) 和 UnequalCuts (4)。除以 $\alpha$ 已使用 $2\alpha=s$。特别 $R,R+c$ 都非增。

按 ThroughLines §3 的记号，在交点前后 $c_-=a,\ c_+=c$，$B$ 下臂为 $d$。于是 $R_- - R_+=d$。这也是把 (4) 取原子，由 [StarTrace](../bulk-jumps/proofs/StarTrace.md) 读出。令 $x=\min\{c,(r-R_+)_+\}$。在 RankTails (1) 取 $y=0,\ u=(x-d)_+,\ v=\min(x,d)$，均满足范围。由 (1)，$B$ 下臂的有号积分非正。原 $A$ 入口的前 $u$ 份不超出 $r$ 截断的范围，且累计量非减。故
$$
                        E(\ell+,r)\le E(\ell-,r) .                \tag{5}
$$
$U^-$ 单独向上跳时同样成立。本文不会在每个交点重新选择标记的次序。

## 3. 非原子部分所需的不等式

记
$$
 S(\ell)=\sup\{r:E(\ell,r)=0\},\qquad
 V(\ell,r)=(r-S(\ell))_+
$$
（整条为零时置 $V=0$）。将 $r$ 延拓到实轴。下面在每个有界名次区间，以 $d\ell\,dr$ 为底测度写密度，以 $D_\ell$ 写第一变量的分布导数。存在局部常数 $K$ 使
$$
   \boxed{\quad D_\ell E
       \ \le\ K E\,d\ell\,dr+K V(\ell,r)\,\partial_r E\,d\ell\,dr .
       \quad}                                                     \tag{6}
$$
核心是移动项的速度在零前缀的右端消失。用所有法向截力代替这个速度，就会丢掉 (3)。

### 3.1 有限表与移动项

按 [ConeTrace §3](ConeTrace.md) 取两道远口和一对内口。内口间照 [TailMotion §2](../bulk-jumps/proofs/TailMotion.md) 列表，含两内口、前 $N$ 个重载排、分位排、弦端补排。外口各增一排，内外同侧口间只用一条长平弦，端值相同。内口外的总轴力积分与总功趋零，选口时还可使口排本身的这两量趋零。全带路径按所过的排隙配到 $\lambda$，在内带的横坐标偏移可要求为内带宽度的常数倍。具体先定外宽，后定更小的内宽，配距及横步删限再以该内宽为准。外带的坏路按 [SideChords §2](../bulk-jumps/proofs/SideChords.md) 一并删除。

将漏排荷载按排号的两端线性权分给表排，$w_i$ 是所得轴力，$U_i$ 是表排标记，$h_i=U_i-C$。$\sum_iw_i=c$。将第 $i$ 排前的全局名次写成 $T_i=R+\sum_{k<i}w_k$。在 $T_j<r<T_{j+1}$ 取
$$
 \theta=(r-T_j)/w_j,\qquad
 \theta_i=1\ (i<j),\quad\theta_j=\theta,\quad\theta_i=0\ (i>j).
$$
左侧范围 $r<R$ 取全零，$r>R+c$ 取全一。定义
$$
 E_N= F-s\sum_iw_i U_i+s\sum_iw_i\theta_i h_i .                   \tag{7}
$$
保留真实的 $F$。由 OrderedMarks §3 和 [LoadQuantiles (2)–(6)](../bulk-jumps/proofs/LoadQuantiles.md)，$E_N\to E$ 于局部 $L^1(d\ell;\sup_r)$，且 $\partial_r E_N\to\partial_r E$ 于局部 $L^1(d\ell\,dr)$。确实每个漏排段内，线性权分给紧邻的两端，仍在该段名次内。改读标记的积分误差以该段荷载乘端点法向位移差控制，再用最大漏排段荷载趋零。重载排本身的同标记份额可保持原次序。

相邻表排 $i,i+1$ 的弦上，令 $\eta_i$ 是穿越路径所有斜步号的算术平均，两端再设 $\eta_0=\varepsilon_-,\ \eta_{\rm 末}=\varepsilon_+$，即进出号。$[\,\cdot\,]$ 指 [ChordBalance (11)](../bulk-jumps/proofs/ChordBalance.md) 的按标签投影取极限。对一整条弦的线性插值求和，有
$$
 s\,D w_i=[\eta_{i-1}-\eta_i],\qquad
                s\,D T_j=-[1+\eta_{j-1}].                         \tag{8}
$$
第一式是只在第 $i$ 个表排为一的线性帽函数的力平衡。第二式用 (4)，$[\varepsilon_-]=M_-$。取常值端测试没有平滑误差。各 $T_j$ 非增，$|D T_j|\le 2\lambda/s$，与表长无关。

在去原子部分按 BV 乘法，先冻结 $\theta_i$ 对 (7) 求导，再补
$$
  s h_j w_j\, D\theta
       =-s h_j\big((1-\theta)D T_j+\theta D T_{j+1}\big).
                                                                    \tag{9}
$$
这可直接由 $w_j\theta=r-T_j$ 求导，无须用 $1/w_j$ 的一致界。对固定表，各条 $r=T_j$ 图在 $(d\ell+\lambda+|D C|+\sum |D U_i|)\,dr$ 下均为零测集；可在开段分别读 BV 公式，或用正部链式法则。

写
$$
       S_p=v_o-v_i-H+\sum_{\rm 斜}\varepsilon\Delta z,
       \qquad L_j=\sum_{\text{到达排 }j\text{ 以前的斜步}}
                                    \varepsilon\Delta z ,
$$
$z$ 为表值线性插值，$v_i,v_o$ 是入口、出口实际法移，$H$ 为所有横步增高。$L_j$ 包含进入 $j$ 所走的最后一弦。则在内部分支有
$$
 (D_\ell E_N)_{\rm na}
  \le -\sum_i\theta_i p_i\,d\ell+
                   [L_j+h_j-S_p]_{\rm na}+\xi_N,\qquad
                        \|\xi_N\|\longrightarrow0.                \tag{10}
$$
这里及下文含 $r$ 的不等式可对几乎每个 $r$ 读，或乘 $dr$。

核对 (10)。冻结系数时用真实功恒等式减去表值 $k_i=U_i-\theta_i h_i$ 的插值水平测试。与 [LocalChords (7)–(9)](../bulk-jumps/proofs/LocalChords.md) 同样，空间导数的负项至多 $\sum(1-\theta_i)p_i\,d\ell+\xi_N$，因为 $C$ 非减。漏排只付全表弦端的一份负变差界。可先对各顶点单独取函数值卷积，再把有限个测度按共同连续处的系数加权。没有把 $\theta_i$ 当成需要平滑的空间测试。用 $[H]=2p\,d\ell$，得到 (10) 的第一项，并可丢掉额外的非正漏排项。斜步项为
$$
   [L_j-S_p]-h_j\big((1-\theta)[\eta_{j-1}]+\theta[\eta_j]\big).
$$
这是在 $j$ 处把 $\theta_i h_i$ 的插值逐弦展开；若 $j$ 是末排还须含出口项 $-\varepsilon_+\theta h_j$。由 (8)–(9) 恰余 (10)。所有表排共同使用一份误差界，参见 TailMotion (7)。左侧分支取 $F-s\sum w_i U_i$，上界为 $[-S_p]_{\rm na}+\xi_N$。右侧分支直接取 $E_N=F-s c C=E$，用 [SideChords (1)](../bulk-jumps/proofs/SideChords.md) 及 (1) 得非原子导数不超过 $4B_0\beta E\,d\ell$，$\beta=G/s$。

### 3.2 到达截断前没有横步时，不会推动名次

用 [ChordSigns (2)](../bulk-jumps/proofs/ChordSigns.md) 在实际路径上逐段比较，删去在表外排走过横步的坏路。$S_p$ 在每段纯斜路上非负，允许趋零误差。若进入第 $j$ 排前没有横步，把进入该排至首个横步间的位置作为截点。按 [ConeTrace (3)](ConeTrace.md)，在 $\lambda_{\rm na}$ 的取样上
$$
                    v_j-v_i\ge |h_j|-o(1).
$$
所以 $L_j+h_j-S_p\le o(1)$。若 $j$ 是外口，首排 $h_1=0$，末排用同号斜步退至下口时起点未必处在下闭锥内。末排与上内口同值，故须另作说明。上内、外口之间没有横步且为平弦，$L_j$ 与上内口的值相同，$h_j$ 也相同，故用上内口即可。下平弦同理。

若进入第 $j$ 排前已有横步，把有横步的较早表排的集合记为 $\mathcal I$。在每个纯斜段上，用 ChordSigns (2) 取常值平均号即可得 $v_{\rm 终}-v_{\rm 始}\ge-|U_{\rm 终}-U_{\rm 始}|-o(1)$。逐段相加，横步增高与 $H$ 的相应部分相消，故
$$
           L_j+h_j-S_p
          \le 2\sum_{i\in\mathcal I}|h_i|+2(h_j)_++o(1).           \tag{11}
$$
在 $j$ 上发生的事件不必列入 $\mathcal I$。纯斜段可从第 $j$ 排分开。坏路用 $C_{B_0}+H$ 统一计费，路径积分趋零，见 ChordBalance (7)–(10)。固定表下的标记及误差均按同一横标签读取，表值的例外只在可数个点。长平弦内的平均振幅按 SideChords §2 处理。无需在奇异连续取样上借用普通长度的代表。

### 3.3 让表长趋于无穷

对每排只取第一个横步，按 ChordBalance §3，标签边缘受 $b_i\,d\ell=q_i a_i\,d\ell$ 控制，其中 $q_i/G$ 是本排真实轴力，$0\le a_i\le 2B_0$。有 $b_i>0$ 时必有 $p_i>0$，且 $h_i>0$ 几乎处处。后者由 (1)、该排负导数与 $C$ 非减得出，见 SideChords §3。因此 (11) 首项的积分上界为
$$
        2\sum_{i<j}b_i |h_i|
                    \le 4B_0G\sum_{i<j}w_i(h_i)_+ .
$$
在 $L^1(d\ell\,dr)$ 中，其右边的上极限受 $4B_0\beta E$ 控制，具体用 (7) 的名次斜率正部积分的强收敛。第二项有上界
$$
              2(h_j)_+\sum_{i<j} b_i .
$$
累计的 $b_i$ 只来自 $r$ 以前的正斜率段，且 $b_i\le 2B_0G w_i$。须防止很小的正斜率在极限中占有正长度。可先只计 $h_i\ge\epsilon$ 的排，这部分所占长度不超过
$$
 \int_{-\infty}^r \mathbf1_{\{\partial_q E(\ell,q)>0\}}\,dq
       +(s\epsilon)^{-1}
                \|\partial_q E_N(\ell,\cdot)-\partial_q E(\ell,\cdot)\|_1
       \le V(\ell,r)+(s\epsilon)^{-1}\|\partial_q E_N-\partial_q E\|_1 .
$$
对 $0<h_i<\epsilon$，把真正重载排按最大荷载的名次固定为可数列。前有限排可用有界收敛，其他排的 $b_i$ 总积分按 [LinePower (5)](../bulk-jumps/proofs/LinePower.md) 与 Cauchy 不等式一致趋零。具体地，$a_i^2\le 2p_i/q_i$，故尾和积分至多 $\sqrt{2\int\sum q_i\,\int\sum_{\rm 尾}p_i}$。新补的排若不在任何固定前段，也在这一尾界内。先令 $N$ 趋大，再令 $\epsilon$ 趋零。因 $(h_j)_+=(\partial_r E_N)_+/s$，所得上界为 $4B_0\beta V\partial_r E$。在无须选 $j$ 的左右外段，此项取零。

最后处理先取极限再去点质量的顺序。$E_N$ 的正跳差有统一测度上界 $C_{B_0}\lambda_{\rm atom}$。固定截断比例时，$F$ 的跳差由真实功式控制。各 $U_i,C$ 的跳差非负，出现在减去的插值测试中；权的变化由 (8) 分部求和，$\sum|U_{i+1}-U_i|\le 2B_0$，截断至多另加常数倍的 $B_0$。由共同连续点逼近可使用任一组单侧值。改变截断比例时，将原截断作用于新权得到的累计长度与目标长度相差至多常数倍的 $\max_i|[T_i]|$，这是因为原截断只在相邻两个 $T_i$ 间作凸组合，外段用端点截取。标记有界，再用 (8) 即得统一的原子上界。如此在 (10) 及各外段上界中保留共同的原子测度，取分布极限后去掉这些点，用 (5) 处理 $E$ 自身的跳差。由 (7) 的强收敛及 (10)–(11) 得 (6)，例如 $K=8B_0\beta$ 足够。

## 4. 零前缀不会缩短

$V$ 对 $r$ 为 $1$-Lipschitz，且关于 $\ell$ 可测。考虑绝对连续曲线
$$
 r(a)=r_*,\qquad r'(\ell)=-K V(\ell,r(\ell)).
$$
在任何有限内段有唯一解。将 (6) 在 $r(\ell)$ 附近以半径 $\epsilon$ 的非负光滑单位质量核平均，令平均值为 $A_\epsilon$。沿曲线的速度抵消 (6) 的第二项，剩余上界为 $2sB_0 K\epsilon$，因 $\partial_r E$ 有界。测试随 $\ell$ 绝对连续，可先光滑逼近曲线，再在分布式中通过极限。因此
$$
      D A_\epsilon\le (K A_\epsilon+2sB_0 K\epsilon)\,d\ell .
$$
$E(a+,r_*)=0$ 给出 $A_\epsilon(a+)\le 2sB_0\epsilon$。积分再令 $\epsilon\downarrow0$，得沿此曲线 $E=0$。其左右代表也为零，因为 $E$ 是一致范数 BV 的曲线。故 $V(\ell,r(\ell))=0$ 几乎处处，曲线恒为 $r_*$，得到 (3)。$\square$

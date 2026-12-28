# 按高度定位贯穿压强

[ChainTransport](ChainTransport.md) 给出全部贯穿链的压力上界。本篇专门估计 [SlitHierarchy](SlitHierarchy.md) 中要求每个长排都提供压缩能量的两端区域。即使在有很多例外的小带内，仍可由上下链配对估算。此处的压力是实际单位接触上的压力。下文所有层都属于同一个构型。

## 1. 外带定理

采用 ChainTransport §1 的 $m,\ell=m-\sigma,a,X,d,F,M,Y=B_y+F$ 及平衡，$0<\sigma\le C_0/m^2$。取正错配 $g=m-\alpha k\asymp1/m$，$b_m=1-\alpha n/m^2\to b>0$ 固定充分小。设 $d\le m^{1-\beta}$，$\beta>0$ 固定。这里不必要求孔内点的深度估计。

以 $y/\ell$ 计高度，$I$ 是有限个固定闭区间的并，包含端点 $0,1$ 也可以。在 $I$ 的一个固定加宽中，全横宽带都与极限孔有固定正间隔，并满足 [ThinDisks 定理 1](ThinDisks.md) 的长排位移假设，取
$$
                         g\le H=o(1).
$$
以 $\mathcal P_I$ 记触及此带 $I$ 的全部最短贯穿链，$r_P$ 取 [IntegerPaths (1)](IntegerPaths.md) 的最小横向流量。

**定理 1**　对每个 $\eta>0$，有
$$
  \boxed{\qquad
     \sigma\sum_{P\in\mathcal P_I} r_P
                    \le C_\eta H d\,m^\eta (Y+M).
         \qquad}                                                  \tag{1}
$$
特别地，用 SlitHierarchy (1)–(2) 的 $w,T,R_i,L_i$，若 $R_i<T$ 且 $d\le C L_{i+1}$，则在 $|w|\ge R_i+\delta$ 上，对每个固定 $\delta>0$，
$$
     \sigma\sum_{P\in\mathcal P_I} r_P
                       \le C_{\eta,\delta}\, d m^{-1+\eta}(Y+M).   \tag{2}
$$
这里 $w=(y/\ell-1/2)/\sqrt3$。它与标号坐标相差 $o(1)$ 不影响这项结论。事实上，此处 $H=g$ 可用，见 ThinDisks §1 及 SlitHierarchy 引理 2 的外部估计。相比全域的 $\sqrt{d/m}\log^2(2m)$，(2) 在 $d$ 相对 $m$ 有幂次节省时再次节省了一个幂次。

## 2. 划分横带

固定 $0<\theta<\min(\eta/3,\beta/3)$，令 $B=C_\theta d m^\theta$。把 ThinDisks 的圆盘加宽固定常数，包含实际站点、标号和所有相邻关系的缓冲。取 $C_\theta$ 充分大，使总半径至多 $B=o(m)$。只在 $I$ 的固定较小加宽中使用它们。

投影至纵轴。把投影区间及距上下实墙二十以内的区间合并，吞掉短于二十的间隙。在两侧再扩至附近的排间中线 $\alpha(j+1/2)$，有实墙时以实墙为界。取这些扩张使每个内切口两侧都有至少两个无例外排，且切口距投影有至少二的间隔。这可在投影外距离四到六处选切口。靠墙距离不足时先并入墙带。对于穿过实墙的圆盘，可用**未截断**的投影计算高度预算。这样得到若干坏带，其余是好带。坏带高度上界记为 $b_s$，包含上述未截断长度，满足
$$
       1\le b_s,\qquad \sum_s b_s\le C B .                         \tag{3}
$$
每个坏带内例外圆盘的横投影并长度也至多 $C b_s$。确实投影相交的许多圆盘的横投影未必短，可在 $b_s$ 中另加该组圆盘的**直径和**。各圆盘只属一组，(3) 仍成立。

待估区间在加宽中选外切口包住，每端用无例外排间切口或实墙。因 $B=o(m)$ 可以做到。对重叠的区间可先合并。以下使用的都是在固定加宽内的整个好带、坏带。每条最短链的高度振幅 $O(\omega)=o(1)$，$\omega=\sqrt{m\sigma}$。它不能跨越内切口，因该处站点离排间中线至少 $.4$。跨越这种切口的接触只能是格斜边，竖分量的模至少 $.8$。故其总荷载至多 $C Y$，用 IntegerPaths (4)。

在一个好带内用实际位移 $u=X-Z$ 测试平衡。内部接触边的定向步 $d_e$ 满足
$$
                        d_e\cdot\Delta u=|\Delta u|^2/2 .
$$
最短链恰走横格步，由横投影 $\ge1-\sigma$ 可知。故其贡献至少为 $\frac12\sum l_e d_{e,y}^2\ge\sigma r_P$。左墙项为零、右墙项非正，另两端截力及体力至多付 $C H Y$。好带数是 $O(B)$，故这些链的总费用至多 $C H B Y$。

## 3. 坏带两端的振幅和中间各层

使用 ChainTransport §§2–4 的共同竖通道 $i_0$、链基准 $z_P$、函数 $v_P$、端口测度 $\mu_P^\pm$ 及相邻链间的 $G_{PQ},h,N,A_{PQ}$。任一坏带 $s$ 内的链有
$$
            \|v_P\|_\infty\le C(H+\sqrt{\sigma b_s})
                                 \le C H(1+\sqrt{b_s}).           \tag{4}
$$
事实上横投影以外，链点的纵坐标与某个 $\alpha j$ 相差至多 $C H$。因全链的振幅为 $o(1)$，这些 $j$ 都一样。每点距这样的链点横向至多 $C b_s$，将圆盘的横投影每端再扩二格即可，因 $b_s=o(m)$ 且格步横跨 $1+o(1)$。用 ChainTransport (3) 及 $z_P$ 也是链上的值即得 (4)。

现在将 ChainTransport (4) 在**各个**坏带中相加。端链的两个未配对口按 (4) 付费。其余体力和上下墙反力也可以用 (4)。合计 $O(H B Y)$。对于带内相邻链，先丢弃距水平实墙不超过 $Kh$ 的层，$K$ 取 ChainTransport §3 的大常数。每带按 $h$ 分尺度至多 $C\log(2m)$ 层，用 (4) 付费，合计 $O(H B\log(2m)Y)$。无需按离孔尖端距离删层，因每个 $h\le C b_s=o(m)$，放大固定倍后仍有固定孔外余量。

令 $L=\log(2m)$。对余下各层，按 $h$ 尺度的有界重数及孔外带 $\nu$ 总量 $O(d)$ 有
$$
    \sum h\le C B,\quad \sum N\le C Ld,\quad
             \sum\sqrt{hN}\le C\sqrt{BLd},\quad
             \sum A_{PQ}\le C d/m .                              \tag{5}
$$
在带 $s$ 中 $h A_{PQ}>\eta_0$ 的层数至多 $C\sqrt{b_s d/m}$，由 $\sum\sqrt{h A_{PQ}}$ 估计。由 (4) 丢弃它们所需费用仍为 $O(H B Y)$。其他层适用 ChainTransport (7)，正向高度差的总误差至多 $C d/m$。

对 $N\le\eta_1$ 的层用该文 (11)。除正向高度差外，给出的总界为
$$
        C B\sigma Y+C M (m B\omega+B d L)/m^2
                         \le C H B (Y+M),
$$
这里用了 $\sum hN\le C B d L$ 以及 $d L=o(m)$。对 $N>\eta_1$ 的层用该文 (18)。平方根项的总和由 (5) 至多为
$$
                C\sqrt{\sigma B d}\,L Y\le C H B L Y .
$$
小量 $\sigma+m^{-3}$ 合计至多 $C H B$，体力项至多 $C M \omega B/m$，因所有坏带合计只有 $O(m B)$ 个点。加上先前各项，得 $C H B L(Y+M)$，吸收对数即为 (1)。$\square$

## 4. 亏损轴上的实际预算

现在 $E=2\sigma/g^2$ 在固定的正紧区间中，$t=t_m(E)=1/\ell$。取
$$
    Z(E)=C_0'+\frac{\mathcal B_n(m)-F_n(t_m(E))}{n}
$$
其中 $C_0'$ 足够大且固定。由带权表面上界及 UniformWindows (3)，$Z\ge1$，且 $Z\asymp d_{\rm cl}$，右值 $Z^+\asymp d_{\rm tr}$。它单调不减。正则段上按 IntegerPaths §2 取可测的最优者、轴和压力。把 $r_P$ 分成 (2) 的外带项 $R_{\rm out}$ 和其余 $R_{\rm in}$，两项均指最小流量的和。由 (2) 及 $F+M=O(1)$，在 $Z\le C L_{i+1}$ 时有
$$
  0\le\frac{n g^2}{2\ell Z}R_{\rm out}
                \le C_{\eta,\delta}m^\eta(1+B_y),\qquad
  \left|\frac{d}{dE}\log Z-\frac{ng^2}{2\ell Z}R_{\rm in}\right|
                \le C_{\eta,\delta}m^\eta(1+B_y).                 \tag{6}
$$
的确，导数正好是 $ng^2p/(2\ell Z)$，而 $|p-R_{\rm in}-R_{\rm out}|\le C m(1+B_y)$。为断言 (6) 不需 $R_{\rm out}$ 中包含所有可能用来抽表的排，只用固定的 $\delta$。

设 $[u,v]$ 位于上述正紧区间，且
$$
          Z^+(u)\le C L_i,\qquad Z(v)\ge c L_{i+1}.
$$
这样的窗由 [NineBands](NineBands.md) 给出，也可在偶数层围绕 $\Theta(R_i)$ 任意缓慢地收缩。置 $Z_*=\min\{Z,c L_{i+1}\}$，端点跳幅不计。则
$$
\begin{split}
  2^{-i-1}\log m - O(1)
   &\le \sum_{u<E<v}\log\frac{Z_*^+(E)}{Z_*(E)}
       +\int_{\mathcal D}\frac{ng^2 R_{\rm in}}{2\ell Z}\,dE\\
   &\hspace{12mm}+ C_{\eta,\delta}m^\eta
                         \int_{\mathcal D}(1+B_y)\,dE ,\\
   \mathcal D&=\{u<E<v:\ E\text{ 正则},\ Z(E)<c L_{i+1}\}.
\end{split}                                                       \tag{7}
$$
这是对 $\log Z_*$ 的有限点数损失分解。左侧用 $L_{i+1}/L_i=g^{-2^{-i-1}}$。若第一项为零且 $\int_{\mathcal D}(1+B_y)\,dE=O(m^{-\zeta})$ 对某个固定 $\zeta>0$ 成立，则中带最短贯穿链必须承担至少 $(2^{-i-1}-o(1))\log m$ 的对数增长，取 $\eta<\zeta$ 即可。具体而言，若 $v-u=O(m^{-\zeta})$ 且竖向反力有次幂上界 $m^{o(1)}$，此推论适用。临界窗收缩到零本身不保证这两个假设。

(7) 是必要的负荷核算。它没有控制 $R_{\rm in}$ 或 $B_y$ 本身。若要由它强迫真跳，尚须把最后两项之和压到左侧以下。

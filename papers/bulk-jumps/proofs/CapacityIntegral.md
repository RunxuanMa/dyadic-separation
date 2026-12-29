# 第一层开窗内新接触图必须承担的连续损失

固定正孔。若没有真跳，几乎全部**对数损失**必须由刚刚越过 [ScoreCapacity (1)](ScoreCapacity.md) 的图承担。这里的“刚刚”是相对于到窗左端的距离。判据同时约束每一个全局最优者的每一种受力支持，可用其他能量下的任意点集直接检验。它不计候选图数。

## 1. 两种损失

取 [WindowSum 定理 1](WindowSum.md) 的窗 $(u,v)$ 和 $L=\log(2m),h=v-u$，$0<\beta<1/2$ 为其中的右端亏损参数。该定理在窗内 $u+\delta$ 处给出有界右迹亏损，$\delta=L^{-3}$。用
$$
 \begin{gathered}
   Q=m\mathcal B_n(m)+A mn,\qquad
   D(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n,\\
   W(E)=\frac{Q-\ell(E)F_n(t_m(E))}{mn}
       =A+D(E)+\frac{Eg^2}{2m}\frac{F_n(t_m(E))}{n},\\
   U(E)=W'(E)=\frac{\ell(E)}m D'(E)+
                      \frac{ng^2}{2m}\frac{F_n(t_m(E))}{n^2} .
 \end{gathered}                                                     \tag{1}
$$
$A$ 取充分大固定常数。由 [UniformWindows (3)](UniformWindows.md) 和带权上界，可使 $W\ge1$ 于整个所用固定能量带，且
$$
      W^+(u+\delta)\le C,\qquad W(v)\ge (1-o(1))m^{1/2-\beta}.
$$
式 (1) 的末项在两行都是 $O(1/m)$。$W$ 在 $a$ 的右跳增量恰为 $\ell(a)/m$ 乘 $[F_n(t_m(a))-F_n(t_m(a)+)]/n$。以下用 $W^+(a)$ 表示右迹。令
$$
    \mathcal J_W=\sum_{u<a<v}\big(W^+(a)-W(a)\big),\qquad
    \mathcal J_{\log}=\sum_{u<a<v}\log\frac{W^+(a)}{W(a)} .
$$
于是 $\mathcal J_W=(1+O(m^{-3}))H_{mn}/n$，$\mathcal J_{\log}\le\mathcal J_W$。分段积分给
$$
          \log\frac{W(v)}{W^+(u)}
            =\mathcal J_{\log}+\int_u^v \frac{U(E)}{W(E)}\,dE .      \tag{2}
$$
精确的原得分分解仍为 $\Delta_{mn}=C_{mn}+H_{mn}$。两次都用左端右迹和右端闭值，端点的右跳没有计入。半代数分段的端点即使有无限斜率也可用单调收敛积分。

## 2. 普通点上每个支持必须满足的不等式

在每个正则 $E$，$G$ 可取任一全局最优者的任一实际正支持。取 $p>1$，定义
$$
       \mathcal T_p=
       \{u+\delta<E<v:\ E\text{ 正则},\
                            (E-u)U(E)>pW(E)\}.
$$

**定理 1**　在 $\mathcal T_p$ 的**每一点**，所有 $G$ 都满足
$$
      \boxed{\qquad u<E-\frac{E-u}{p}<a_G<E .\qquad}               \tag{3}
$$
特别是在 $s\le E-(E-u)/p$ 的固定能量带内，任何点数至少为 $n$ 的可行点集都不含 $G$，允许任取子集、重标和方形对称。在更早的 $s\le E-2(E-u)/p$，每份实际竞争者还必须满足
$$
                        J_X(Y,s)>W(E) .                          \tag{4}
$$
$J_X$ 用 ScoreCapacity §3 的物理荷载和实际离开接触或墙的距离。

在 $\mathcal T_p$ 以外的对数连续损失，以及全窗必须由真跳和 $\mathcal T_p$ 支付的实际损失，分别满足
$$
  \boxed{\begin{split}
     \int_{(u,v)\setminus\mathcal T_p}\frac{U}{W}
                 &\le C+p\log(h/\delta),\\
     \mathcal J_W+\int_{\mathcal T_p}U
                 &\ge(\delta/h)^p W(v)-C .
  \end{split}}                                                      \tag{5}
$$
第一行也可用于整个窗内存在某个 $G$ 满足 $a_G\le E-(E-u)/p$ 的全部正则点。

**证明。** 在 (3) 用 ScoreCapacity (6)，(4) 用其 (8) 和 $W(s)>0$。至 $u+\delta$ 的全部损失有界，余下非指定点用 $U/W\le p/(E-u)$ 即得第一行。对 $W(E)(\delta/(E-u))^p$ 从 $u+\delta$ 的右迹积分到 $v$ 的闭值，非指定的正则部分导数非正。指定部分导数至多为 $U$，各跳增量至多为原增量，得第二行。$\square$

例如取 $p=L^{1/2}$。因 $h=O(1)$，$p\log(h/\delta)=o(\log m)$。从 (2)、(5) 得
$$
 \begin{split}
  \mathcal J_{\log}+\int_{\mathcal T_p} U/W
      &\ge(1/2-\beta-o(1))\log m,\\
  \frac{H_{mn}}n+\int_{\mathcal T_p} D'(E)\,dE
      &\ge m^{1/2-\beta-o(1)} .                                  \tag{6}
 \end{split}
$$
第一行还保留 (2) 右侧除 $o(\log m)$ 外的全部量。若无跳，(3) 要在对数损失比例 $1-o(1)$ 上成立。在实际损失上第二行是幂次结论，不声称比例为 $1-o(1)$。两项的大小均不要求 $mg\le .51$。把 $\mathcal T_p$ 换成所有支持均通过 (3) 的点集仍成立。若能在所有正则点找到一个相反的支持，则累计真跳幅有上述幂次下界。

## 3. 覆盖固定单位和跨点数的比较

对任意开能量窗 $(a,b)$ 在同一固定带内，给定 $r>0$ 和 $M\ge1$。若正则 $E$ 满足 $W(E)\le M$ 且某个 $G$ 有 $a_G\le E-r$，则 $U(E)\le M/r$。故这些正则点的原归一连续损失至多
$$
                  (1+O(m^{-3}))\frac{M(b-a)}r .                  \tag{7}
$$
允许每一点更换证明用的最优者和支持，甚至更换检验 (1) 的反向构型。没有假设所用反向构型之间存在连续运动。

在 [ShiftWindow](ShiftWindow.md) 的点数平均中固定 $0<\eta<1/6$，用该文允许的 $\gamma>1/6-\eta/2$，取 $r=m^{-1/6+\eta}$。任意固定 $B_0>0$，除 $O(m^{2-\eta/4})$ 个点数外，若该文开子窗无跳，则从左端右迹起的前 $B_0$ 个归一化单位中，除 $O_{B_0}(m^{-\eta/4})$ 个单位外，**每个** $G$ 均满足
$$
                              E-r<a_G<E .                        \tag{8}
$$
事实上该段 $W\le M=O(1+B_0)$，平均上界是 $O_{B_0}(m^{-\eta/2})$，使用 Markov 不等式即可。还可以直接剔除 $U\le2M/r$，使 (8) 所用点同时满足在 $s\le E-r$ 的 (4)。和 [WallThreshold (4)](WallThreshold.md) 可以在同一批点上使用，另付该文的例外数。一个条件限制竖向力，另一个约束原图在所有方向上的反向实现。

## 4. 有界种类的比较从何处失效

取 [InversePopulations](InversePopulations.md) 的 $c_0\le mg\le.51$、$h_0=C_Hm^{-1/9}$、$e_n$ 及各组。也使用 [ResetBands §4](ResetBands.md) 给出的显式带上的开窗。取任意 $h_0\le h\le h_*$，$h_*$ 可缩小。在每组点数上，用
$$
               a_n=e_n-C_1 h,\qquad b_n=e_n+C_2 h ,
$$
$C_1,C_2$ 充分大固定，$C_1\ge 2$。由 FiniteProfile (1)–(2) 及单调性，$W^+(a_n)\le C$，$W(b_n)\ge c C_2^{9/2}$，可取后者大于前者至少二。这里只要求子窗在固定能量带内部。若要求严格落在 WindowSum 的开窗中，取 $h=h_0$，用其左右端余量及 FiniteProfile (1)–(2)，如 ResetBands §4。

假设 $H_n((a_n,b_n))/n<1/4$，其中 $H_n$ 是对应间距开窗内的原跳幅和。则前一个单位的 $W$ 增量中至少 $3/4-o(1)$ 是普通连续损失。给定充分大固定 $K$，由 (7) 对 $r=Kh$ 的估计，这些点中至少 $1/2$ 个单位的 $W$ 增量具有
$$
                e_n-(K+C_1)h<a_G<e_n+C_2 h                       \tag{9}
$$
对所有 $G$ 成立。若中途跳过一个单位的终点，只计该跳以前的连续量，仍有上述下界。

将原来的 $c/h$ 个不同的组再抽稀固定倍，可使 (9) 的能量段按组严格分开，且不同组之间有至少 $h$ 的空隙。理由是 $e_n$ 在一个组内变动 $O(h)$，中心按 $h$ 分离。因此若在这些点数上有一族**与点数无关的实数** $\mathcal A_m$，使每个正则点在首单位中都能取一个 $G$ 令 $a_G$ 到 $\mathcal A_m$ 的距离至多 $h/4$，那么 $|\mathcal A_m|=o(1/h)$ 蕴含至少 $c m^2 h$ 个点数有累计 $\ge n/4$ 的真跳。允许删去每窗不足 $1/2$ 个单位的普通损失。反方向，在没有这些跳幅的组中，(9) 必须给出按组分离的新数。此处**没有**证明可用这样的短名单。

还有一个无需计算 $a_G$ 的结论。按能量从低到高抽取上述分离组，组内任取满足小跳幅假设的点数，组间点数严格递减。由 InversePopulations §1 的 $G(y)$ 非减、各组的支撑区间不交且按序排列即知。对高能量组中满足 (9) 的正则最优者，其任何正支持都不能在低能量组的整个相应子窗内嵌入**任何**可行构型，因为后者点数较多，且其能量低于 (9) 的下端。用 $h=h_0$ 时，在没有真跳的假设下，这就要求至少 $c m^{1/9}$ 个分开的组满足这种单向禁止嵌入的关系。只是按不同点数分别数出很多图，并不能给出这个关系。

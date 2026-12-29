# 在原网格上修补高分构型

这一恢复不改变 $m,k,n$。在两侧各保留若干段真实排，修复短排和长排的方式不同。短排能在扣宽后居中，长排须同时照顾两面墙。水平修补在相邻斜步上有竖向费用，因而本篇给 $mg$ 加上小常数上限。

## 1. 定理

采用 [RowIslands](RowIslands.md) 的固定正孔紧带、
$1.28\le E\le1.31,\ \ell=m-Eg^2/2$。设
$$
                   0<c_0\le mg\le .51 .
$$
特别地，包含 $m^2-3q^2=1,\ k=2q$ 的充分大网格，此时 $mg\to1/2$。

**定理 1**　存在常数 $C_1,C_2$，使得对充分大的 $m$ 一致有
$$
       \boxed{\quad d_{\rm cl}(E)\le m^{.001}
            \quad\Longrightarrow\quad
            d_{\rm tr}(E-C_1m^{-1/10})\le C_2 .\quad}              \tag{1}
$$
右边的 $d_{\rm tr}$ 指严格右迹的亏损。只要有一个满足左边亏损界的可行构型就够。构造保留原晶向和奇偶性，原构型的缺陷及孔边无须可补。结论不涉及原全局最优者的连续选取。

令
$$
     \delta=m^{-1/5},\quad \lambda=10^5\sqrt\delta,\quad
     b=1-\lambda,\quad \sigma=Eg^2/2,\qquad
     \widehat\sigma=(1-3\lambda)\sigma,\quad
     \widehat\ell=m-\widehat\sigma .
$$
此处 $b$ 仅表示位移缩放因子。只考虑 $\lambda<.01$ 的充分大网格。我们在边长 $\widehat\ell$ 的方形中，以单位分离重新放置一张中间有孔的网，所有位移为 $O(g)$。

## 2. 水平方向

取 RowIslands 定理 1 的实际排，写 $g(U,V)$ 为原始物理位移，$V$ 从近水平墙向内。先把每一保留排的位移乘 $b$，横向再加修正 $v_i$。纵向只会逐排整体平移。为简便，用 $i$ 依次编号同排各点，原横步为 $(1+g\Delta U_i,y_i)$，$y_i=g\Delta V_i$。定义
$$
 h(y)=1-\sqrt{1-y^2},\quad c_i=b h(y_i)-h(b y_i),\quad
             C_j=\sum_{i\text{ 在排 }j}c_i .
$$
则
$$
  0\le c_i\le (1+O(g^2))\lambda y_i^2/2,\qquad
           h(b y_i)\ge(1-3\lambda) h(y_i).                        \tag{2}
$$
确实 $h(y)=y^2(1/2+O(y^2))$，括号为 $y^2$ 的光滑函数。把 $c_i$ 对 $b$ 在一附近展开，或用均值定理，得到 $c_i=b\lambda y_i^2/2+O(\lambda y_i^4)$，$y_i=O(g)$。第二式亦由 $h(b y_i)/h(y_i)=b^2(1+O(\lambda y_i^2))$，零差时直接成立。

目标是
$$
                     \Delta v_i\ge c_i-b L_i,\qquad
                  L_i=g\Delta U_i+h(y_i)\ge0 .                    \tag{3}
$$
这保证新步的横投影至少为 $\sqrt{1-b^2 y_i^2}$。
短排取 $v_0=-C_j/2,\ \Delta v_i=c_i$，得 $|v_i|\le C_j/2$。它本来离两墙至少半格，$C_j=O(\lambda m g^2)=O(g)$。

长排有两端余量 $L_{\rm left}=g U_0,\ L_{\rm right}=-\sigma-g U_m$，均非负，且
$$
           L_{\rm left}+L_{\rm right}+\sum L_i
                              =\sum h(y_i)-\sigma .
$$
由 (2)，$C_j-(b\sigma-\widehat\sigma)$ 至多为上述总余量乘 $b$。取 $q_{\rm left},q_{\rm right},q_i$ 介于零和各自余量乘 $b$ 之间，其和恰为 $(C_j-b\sigma+\widehat\sigma)_+$，此和不超过 $C_j$。令
$$
                    v_0=-q_{\rm left},\qquad
                    \Delta v_i=c_i-q_i .
$$
每个 $|v_i|\le C_j$，且 $b g U_0+v_0\ge0$，
$b g U_m+v_m\le-\widehat\sigma$。这给出了 (3) 和两个实际墙条件，即使原来两端都未贴墙也成立。

记 $T_j=C_j$ 于长排，$T_j=C_j/2$ 于短排。用 RowIslands (2)，两半一共四类排，有
$$
       \sum_j T_j \le (3/2+o(1))\lambda m g^2 .                   \tag{4}
$$
这里每半长排和短排的平方和分别各有一份 $m$。若把短排按两墙都受约束的长排估计，本证明会失去所需的数值余量。

## 3. 斜步和缝合

每一保留排的向内竖位移为
$$
                      b g V_{ij}+s_j ,
$$
其中平移 $s_j$ 按距近墙由近到远递增。对横号差符号 $\varepsilon=\pm1$，置
$$
          f_\varepsilon(x)=\sqrt{1-(\varepsilon/2+x)^2}-\alpha .
$$
在所用横位移差上 $|f'_\varepsilon|\le .59$，因 $1/\sqrt3<.59$ 且位移趋零。若原相邻保留排 $j,j+1$ 属同一段，原斜步有 $g\Delta V\ge f_\varepsilon(g\Delta U)$。由二阶导数有界，
$$
        f_\varepsilon(bx+z)-b f_\varepsilon(x)
                      \le .59|z|+C\lambda x^2 .
$$
这是 $f_\varepsilon(0)=0$ 时的两点插值余项。故在本段内取
$$
 s_{j+1}-s_j=.59(T_j+T_{j+1})
              +C\lambda g^2(\|U_j\|_\infty+\|U_{j+1}\|_\infty)^2   \tag{5}
$$
即可，$C$ 为充分大的固定常数。第二项对所有这样的排对合计 $o(\lambda g)$，由排数 $O(m)$ 和 $\|U_j\|_\infty\le m^{-.02}$。

各段之间仅放一条新的短排。令 $P,Q$ 为两端长排，取
$$
         s_Q-s_P=.59(T_P+T_Q)+C g m^{-.15} .                      \tag{6}
$$
新短排的横移全为零。任一新短排位置的两个下方长排邻点（按向内方向）要求的竖位移下界，是这两点向内竖位移的较大者加 $.59(T_P+g m^{-.15})$，此处取充分的界。上方两个邻点给可用上界，是两点向内竖位移的较小者减 $.59(T_Q+g m^{-.15})$。任意一对上下邻点原横距至多一，故由 RowIslands (3) 及有缓冲端排的横移界，(6) 中 $C$ 足够大时两界相容。逐点取区间中点。横步本有单位横距，竖墙和斜步也已满足。

对于两侧最靠近外墙的保留排和最靠近中带的保留排，还各预留一次接头费用
$$
                      w_j=.59 T_j+C g m^{-.15}.                  \tag{7}
$$
这足以使任一外接斜步在竖位移的向内增量至少 $w_j$、另一排横移模至多 $\widehat\sigma$ 时满足长度要求。由 (4)–(7)，每个保留排的 $T_j$ 被计两次，包括只有一条长排的段。切口数 $O(m^{.024})$。两半在所有排间和接头的总费用上界为
$$
         (3\cdot .59+o(1))\lambda m g^2+o(\lambda g)
                                          \le .91\lambda g .      \tag{8}
$$
这里 $3\cdot .59\cdot .51=.9027$，且 $.15-.024>.10$。这一步用到了 $mg$ 上限。

## 4. 补足近墙排数

在每半从近墙算起，令原格最后一条保留排的新排号为最接近 $2m(H+2\delta)$ 且具长排奇偶性的整数。保留排按原段内的奇偶和次序连续放置，段间加上述一条短排。因为共有 $N$ 条长排，占用从第一条至最后一条的 $2N-1$ 排，故第一条的新排号 $P$ 由 RowIslands (1) 满足
$$
                     20\delta m\le P\le 50\delta m.
$$
前缀占排号 $j=0,\ldots,P-1$。这里恢复半步横指标 $i=0,\ldots,2m$ 的相应奇偶类。取
$$
     L_0=4P+20,\qquad
     Z_{ij}={\bf1}_{\{\operatorname{dist}(i,L_0\mathbb Z)\le j+2\}},
     \qquad v_{ij}^{\rm in}=100 g\sqrt\delta\,Z_{ij}+2j\widehat\sigma .
$$
$v^{\rm in}$ 是全部向内竖位移。沿任一向内斜步 $Z$ 不减。每一排在每个完整周期内既看到高值也看到低值。更具体地，离任一周期起点最近的右侧允许指标在距离一以内，靠近半周期的允许指标在距起点至少 $2P+9$ 处。因而各排有至少 $1/(200\delta)$ 个高度跳步。给每个跳步横向扣宽 $h(100g\sqrt\delta)$，累计从零开始，封顶 $\widehat\sigma$，以负的累计值作为横移。每排足以达到封顶，因为 $h(y)\ge y^2/2$。所有横步和竖墙条件成立。每个斜步横移差至多 $\widehat\sigma$，向内竖位移增量至少 $2\widehat\sigma$，故也成立。近水平墙条件直接由非负性得到。

前缀向内位移至多 $101g\sqrt\delta$，因为 $m\widehat\sigma=O(g)$。第一条保留排的平移取
$$
                       s_P=102g\sqrt\delta+w_P .
$$
由 RowIslands 第一排下界，接头符合 (7)。排间继续按 (5)–(6) 递推。令 $J_-,J_+$ 为两侧最后的保留排，$S_\pm=s_{J_\pm}+w_{J_\pm}$。由 (8)，有
$$
                 S_-+S_+\le .91\lambda g+204g\sqrt\delta
                             \le .92\lambda g .                   \tag{9}
$$
全部保留排、缝合短排及前缀的位移均为 $O(g)$。

## 5. 中带

在当前孔内取同心缩小的支撑矩形，半宽和半高 $p,q>0$ 满足 $p+q=R-\delta$。用 [BridgeGrid (3)](BridgeGrid.md) 原支撑矩形和孔内含的固定圆盘即可，矩形到孔外的距离至少为 $c\delta$。暂删一个稍小于 $K$ 的同心缩本 $K_2$ 中的全部标号，使矩形及其 $c'\delta$ 邻域在 $K_2$ 中，且 $K_2$ 到孔外仍有 $c'\delta$ 余量。两接头在 $w=-a_-,a_+$，其中 $a_\pm=R-2\delta+O(1/m)$，不遇删点。

按 [SlitTables §4](SlitTables.md)，在余下中带从下至上以所有斜步作有向边，包括从 $J_-$ 出发及到 $J_+$ 的斜步。任何贯穿两端的有向路，在 $w=\pm q+O(1/m)$ 必在矩形同一侧。如在左侧，其两端横坐标均至多 $1/2-p+\max(a_-,a_+)-q+O(1/m)<1/2$。右侧同理。两端横距至多 $a_-+a_+\le2R$。因此由 RowIslands (4) 和 (9)，沿任一可达端点对 $(x,x')$ 有
$$
 b g V_{J_-}(x)+ S_- \le
                 g-\widehat\sigma-b g V_{J_+}(x')-S_+.            \tag{10}
$$
这里 $g-\widehat\sigma$ 是**新**两参考墙之间的余高，$\widehat\sigma/g=O(m^{-1})$ 及 $m^{-.14}=o(\lambda)$，而两末排的表值按原构型提取。

每个中带标号的基准向上竖移 $v$ 取到达该处的所有下端点 (10) 左式与 $-4g$ 的最大值。沿有向边不减，且到达上端前不超过 (10) 右式，因右式一致大于 $-4g$。有 $|v|\le4g$。在中带内，再按 BridgeGrid (15) 用半宽参数 $p+q$，即
$$
 \begin{array}{c|cc}
     &J&A\\\hline
       w\le-q & {\bf1}_{|\xi|\le p+q+w}
                         &{\bf1}_{\xi\ge-(p+q+w)}\\
       |w|<q &0 & {\bf1}_{\xi\ge0}\\
       w\ge q &-{\bf1}_{|\xi|\le p+q-w}
                         &{\bf1}_{\xi\ge-(p+q-w)}
 \end{array}
$$
取实际位移 $(-\widehat\sigma A,v+20gJ)$。两接头排不加此项。

核对邻步。接头处的锥半宽至少 $\delta/2$，在 $w=\pm q$ 处删点有余量。水平步的 $A$ 改变时 $J$ 也改变一，竖差的模至少 $12g$，足够补偿横向扣宽。若 $A$ 不变，横距为一。沿中带向上斜步 $J$ 不减，$A$ 改变必伴随 $J$ 增加。事实上下锥左界向左移动一个斜步的横距，上锥左界向右移动同样距离，不能以一步横跨整个锥，换式处则由删点缓冲保证相邻排在保留处只有左右之分。斜步均满足长度要求。在两接头，$20gJ$ 只增加所需的向内竖向余量，(10) 和接头费用 (7) 足够。中带在左、右墙的横移分别为零与 $-\widehat\sigma$。全部位置都已检查到墙，非格邻点原距至少 $\sqrt3$，扰动 $O(g)$ 不影响分离。

最后按 [OuterResonance §4](../../paths/OuterResonance.md) 取参考网最高势的 $n$ 个标号。这里 $K$ 与按 $\alpha n/m^2$ 取的孔只差 $O(m^{-3})$，坐标中 $k/(4m)$ 与 $T$ 只差 $O(m^{-2})$。势的条带误差 $O(m^{-1})$，而 $c'\delta\gg m^{-1}$，故所取标号都在 $K_2$ 外。原网得分为 $\mathcal B_n(m)+O(n)$，$O(g)$ 移动及方形归一化共改变至多 $O(nmg)=O(n)$。所得能量 $(1-3\lambda)E$ 严格超过 $E-C_1m^{-1/10}$，例如取 $C_1=5\cdot10^5$。故可用于后者严格右迹，再用 [UniformWindows (3)](UniformWindows.md) 比较参照分数，得到 (1)。$\square$

**适用边界。** 此处全网的格位是重造后的，不能由此得出原全局最优者已经没有缺陷。$C_1$ 只给渐近结论一个固定常数，没有给有效网格门槛。

# 一侧有孔的多排替换，接回只付线性费用

在 [TiltTransport](TiltTransport.md) 的应用中，若同排两端均被挡住，统一竖移的费用可达 $\sqrt h$。在切点一侧、距切点有小而固定的转角时，可以把外接边做成沿格排单调的形状。各排分别作水平平移，竖移沿两组朝孔格步传递，**不把误差沿长弧累加**。

## 1. 一段孔边及其接缝

物理方形 $[0,\ell]^2$，单位分离，$n\asymp m^2,\ell\asymp m$。$X$ 为闭约束可行者。取格坐标
$$
              (x,\alpha y)=(i+j/2,\alpha j),\qquad
                   i=x-y/2,\quad j=y ,
$$
原点和方向可选，$\Lambda$ 对应整 $i,j$。格排朝孔方向为 $j$ 增大。实际点的最近格位记为 $p(P)$，并列任取。选一段当前孔边，在此坐标写成 $j=\varrho(i)$，假设
$$
                      0<\gamma\le \varrho'\le 1/10.               \tag{1}
$$
取宽 $L=b-a$ 的整数区间 $[a,b)$，以及大整数 $H$，$L$ 为 $H$ 的整数倍，$H\le L$。分成 $L/H$ 个宽 $H$ 的小段，编号 $t$。$H=o(m)$，全段连同所用缓冲距墙至少十。假设在 $a-20\le i\le b+20$、离图的纵深差 $O(H)$ 的邻域，真实点满足
$$
                              j\le\varrho(i)+C_* .                 \tag{2}
$$
只需取 $|j-\varrho(i)|\le 5H$。令物理经验势 $U(Z)=n^{-1}\sum_{P\in X}|Z-P|$。假设在这个邻域有
$$
                F\asymp1,\qquad
           \operatorname{Lip}(U/(\alpha F)+y)\le\epsilon,\qquad
                \operatorname{osc}_{j=\varrho(i)} U\le C_* ,       \tag{3}
$$
$\epsilon$ 如 [SeamTerms](SeamTerms.md)，斜率和 Lipschitz 约束的相容性会在应用中另查。常数可以依赖 $\gamma,C_*$ 和固定尺度数据。

选 $H\le q\le2H$，用 $j=\varrho(i)-q$ 作外接底边。在第 $t$ 段横向两端各扩大十、竖向距这条底边十以内，每个实际点距格位、每个格位距实际点均至多 $h_t$。要求 $0\le h_t\le\eta_0$，$\eta_0$ 是充分小的固定常数。实际点的 $i,j$ 指其实数坐标。距格位很小时最近对应唯一且互为最近。不对两端竖切口从底边到孔边提出完整性条件。

选 $A$ 为 $X$ 中最近格位 $(i,j)$ 满足
$$
                a\le i<b,\qquad
        \varrho(i)-q\le j\le\varrho(i)+C_1                       \tag{4}
$$
的点。取 $C_1>C_*+10$ 足够大但固定。替换格位的备选集 $\Omega$ 由 (4) 把横区间收为 $[a+5,b-5)$ 得到。端部损失单独收费。记 $N=\#A$，$E_A=\sum_{P\in A}\operatorname{dist}(P,\Lambda)$。

**定理 1。** 对所有充分大的 $H$ 有 $N\le\#\Omega$。存在把 $A$ 换成同样多点、其余站点不动的实际可行者 $X'$，满足
$$
 \boxed{\quad
  \frac{\ell}{n}(S_\ell(X')-S_\ell(X))\ge
      c E_A-C\left[ H^2\left(1+\sum_t h_t\right)
                                  +\frac{L^3 H^2}{m^2}\right].\quad}     \tag{5}
$$
保留原方形和全部单位分离。若检验的是闭值全局最优者，左边非正。

**点数。** 由截断 Voronoi 胞（[FreeEdge (3)](../../paths/FreeEdge.md)），每个点在半径 $1/\sqrt3$ 内可分给不交的面积 $\alpha$。格坐标的面积因子为 $\alpha$。由 (2) 和最近格位的距离界，这些胞只需 $a-3\le i\le b+3$，$\varrho(i)-q-4\le j\le\varrho(i)+C_*+4$，故 $N\le (L+6)(q+C_*+8)$。另一方面 $\#\Omega\ge (L-10)(q+C_1-1)$，$q\le2L$，故 $C_1=C_*+100$ 即足够。号码只按高度和横区间计，允许原来多点近同一标号。

## 2. 选出未平移的格位

$N=0$ 时不动。其余取 $\tau$ 是 $U$ 在 $\Omega$ 上的第 $N$ 大值，$P_*$ 为任一对应的 $N$ 个最大格位的集合。先证明
$$
               \sum_{P_*}U-\sum_A U
                   \ge c E_A-C H^2(1+\sum_t h_t).                 \tag{6}
$$

取所有距 $A$ 严格小于一的格位，但排除那些满足 $a\le i<b,\ j<\varrho(i)-q$ 的格位，得 $B$。先不管 $B$ 和 $\Omega$ 的差别。被剔除且距 $A$ 小于一的格位，只在距底边固定厚度内。这里用到每个 $P\in A$ 的格位满足 (4)，以及任意物理距离 $s$ 在两格坐标上各至多改变 $s/\alpha$。故剔除格位 $p$ 有距它至多 $h_t$ 的近点，近点不属于 $A$，因为其最近格位为 $p$。真实分离给 $\operatorname{dist}(p,A)\ge1-h_t$。每小段剔除的格位数至多 $C H$，每格至多涉及有界多个短缺点对。这同时验证 [SeamTerms](SeamTerms.md) 中 $Y_0$ 不交。

以 $V=(U-\tau)/(\alpha F)$ 应用该文 (1)。先在 (3) 的区域定义 $V$，将 $V+y$ 用同一 Lipschitz 常数延到全平面。所有 $A,B,\Omega$ 及出现短缺的格位均在原定义区内，且其 $|V|\le C H$，因为在图上的振幅有界。故 $M_*\le C H^2\sum h_t$。$B$ 中不在 $\Omega$ 内的格位只可能在横向两端的有界宽度内，共 $O(H)$ 个，竖向上端利用 (2) 即知。代入得
$$
   \sum_{\Omega}V_+-\sum_A V\ge c E_A-C H^2(1+\sum_t h_t).
$$
左边乘 $\alpha F$ 正好为 (6) 左边，因实际选取数为 $N$。未把候选空位当作实际新增点。

## 3. 同排接回

对所有 $(i,j)\in\Omega$ 先定义位移。对于横坐标小段 $t$ 取整数区间
$$
 I_t=\mathbb Z\cap[\min_t\varrho-q-4,\ \max_t\varrho-q+4],\qquad
                    d_j=2\max_{t:j\in I_t} h_t
$$
（空最大值为零）。第 $j$ 排全体位移的横分量取 $-d_j$。余量向孔内传递。在 $\Omega$ 上由每个格位向下一层的两个内邻 $(i,j+1),(i-1,j+1)$ 画弧，若在 $\Omega$ 内。取 $b_{ij}$ 为所有止于该点的有向路的最大值，路值定义成
$$
              4(h_{t_0}+d_{j_0})+\sum_{\rm 步}|d_{k+1}-d_k|.
$$
这里 $t_0,j_0$ 是起点小段和排号，$k$ 是各步出发排号，允许零步。最终物理位移是 $(-d_j,b_{ij})$。

每条路的 $i$ 不增。故 $j-\varrho(i)$ 每步至少增一，路长至多 $q+C_1+1\le 3H$。在止点所在小段 $t$ 考察这些排号，所有影响 $d_k$ 的小段编号都距 $t$ 至多 $C_\gamma$，因为 $\varrho'\ge\gamma$。在相应排号段内，$d_k$ 的总变差至多 $4\sum_{|s-t|\le C_\gamma} h_s$，把区间常值脉冲逐个取最大，变差不超过变差之和。于是
$$
   |d_j|+|b_{ij}|\le C\sum_{|s-t|\le C_\gamma} h_s,\qquad
          \sum_{\Omega}(|d_j|+|b_{ij}|)\le C H^2\sum_t h_t .        \tag{7}
$$
取 $\eta_0$ 小使每个位移小于 $.01$。这样就只需核查邻格。

* 在 $\Omega$ 内，同排横距不变；对斜步 $b_{i',j+1}-b_{ij}\ge|d_{j+1}-d_j|$，故沿任一斜步的投影不减。非邻格距离原来至少 $\sqrt3$。
* 若外部未动点能与新位置相撞，其最近格位必在该格位两物理单位内，不能越过横向端点，也不会超过上端（由 (2)）。故其格位低于 (4) 的底边。于是它在所要求的底边缓冲内，确为距对应格位至多 $h_s$ 的近点。非邻格无碍，同格不可能。
* 外部同排邻格只能在右，因为 (1) 单调。此格所在小段 $s$ 有 $j\in I_s$，故 $d_j\ge2h_s$，水平分离足够。外部斜邻格只能在低一排，因为朝孔两个邻位都满足 (4) 的下界。此时也有 $j\in I_s$，用 $\alpha b_{ij}-.5d_j\ge h_s$，沿原斜步的投影至少一。

这些检查适用于任一子集，故对 $P_*$ 成立。所有点仍在受方方形内。$b_{ij}$ 与 $d_j$ 的费用由 (7) 以及 $U$ 的一阶 Lipschitz 界支付。将最终新点的计数测度减 $A$ 的计数测度记为 $\Delta$，则
$$
    \frac{\ell}{n}(S_\ell(X')-S_\ell(X))=
       \int U\,d\Delta +\frac1{2n}\iint |P-Q|\,d\Delta(P)d\Delta(Q).
$$
$\Delta$ 的支撑直径 $O(L)$，总变差 $O(LH)$，故二次项绝对值至多 $C L^3 H^2/m^2$。代入 (6) 得 (5)。$\square$

若还需估计 (2) 式 [SeamTerms](SeamTerms.md) 的正余项，可在 (5) 右边一并保留正固定倍。截线应为本节的 $V=0$，不能直接以连续孔边代替。反向弧可把横向反射后使用。常数在 $\gamma\downarrow0$ 时未控制，不能把 (7) 中的传播直接穿过切点。

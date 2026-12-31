# 按横荷载分位选排可逼近全部真实标记

[ChordBalance](ChordBalance.md) 的有符号一阶矩误差用整条翼的两端控制。这里给出独立的局部办法，适用于任一晶向、任意内段，**没有对法向力原子的要求**。甚至可在横荷载积分中用绝对误差。应用见 [LocalChords](LocalChords.md)。

## 1. 局部设置

在 [LinePower §§1–2](LinePower.md) 中取一条任意晶向线的紧内段，切向坐标 $x$ 在区间 $I$，用稍大矩形作缓冲。旋转使该向水平，选任一法向为上方，旋转后 $W=(s u,v)$，$s=\sqrt3$，$|u|+|v|\le B$，取 $mg\to G\in(0,\infty)$、$\beta=G/s$。同样可取 [WingTraces §1](WingTraces.md) 的整翼 $I=(0,L)$。要求在缓冲内全部标号匹配，真实格位移为 $gW$，最小距离一，非负实际平衡有局部截力界且体力总模趋零。所用横坐标为参考坐标除以 $m$，横步长 $1/m$。记法向截力弱极限为 $\Lambda$。

取趋向本线的上下两道口，带内共 $o(m)$ 排。用 [RowMoment](RowMoment.md) 的 $Q_{mk}$，即在第 $k$ 排的每个格段上取 $mg\,l_f$，无荷载填零。$u_{mk}$ 为该段左端读数。缓冲区内有
$$
      \sum_k Q_{mk}\le C_0,\qquad
        D_{\to}u_{mk}\ge-C_0/m\quad\text{逐格},\qquad
        \Delta(v+\varepsilon u)\ge-C_0g\quad\text{逐斜步}.        \tag{1}
$$
第一式由竖切口界。第二式的 $D_{\to}$ 表示一步差。整翼在移动右口以后可将 $Q_{mk}$ 填零，以下内点证明不碰到这一端。取全部横边带真实标记的极限
$$
               dx\sum_k Q_{mk}(x)\delta_{u_{mk}(x)}
                         \ \rightharpoonup\ dx\,\nu_x .
$$

给定整数 $N\ge1$。可预先列入任意多个排，但排数对固定 $N$ 有界。再列入上下两端、下面的分位排和任意附加排，仍要求排数对固定 $N$ 有界。允许排号随 $m$ 变化。取子列，按顺序固定这张表的大小、各表排的强 $L^1$ 横移极限 $U_j$、弱星竖移极限 $V_j$、横荷载强 $L^1$ 极限 $q_j$。单排强收敛见 [RowMoment §1](RowMoment.md)，也适用于旋转后的格，因为仅用 (1)、相邻口的力和本排平衡。各对表排有
$$
                 V_b-V_a\ge |U_b-U_a| \quad(a<b)                  \tag{2}
$$
按 $dx$ 几乎处处，沿同号斜线相加即可。

用 [ChordBalance (1)](ChordBalance.md) 的插值 $z_k$ 与 $\mu_{ab,x}$。即表排读 $U_j$，夹在相邻两表排之间的按实际排号线性插值，空隙内所有 $Q_{mk}\,dx$ 带插值系数 $\theta=(k-a)/(b-a)$ 取极限为 $\mu_{ab,x}(d\theta)dx$。记插值标记测度为
$$
        \widehat\nu_{N,x}=
            \sum_{\rm 表}q_j\delta_{U_j}
             +\sum_{a,b}\int\delta_{(1-\theta)U_a+\theta U_b}
                                             d\mu_{ab,x}(\theta) .
$$

**定理 1。** 可以只多选 $O(N)$ 个分位排，使得对几乎每个 $x$，$\nu_x$ 和 $\widehat\nu_{N,x}$ 有等质量耦合，其绝对差代价至多 $e_N(x)$，其中
$$
             \|e_N\|_{L^1(I)}\le C N^{-1/2},\qquad
                       e_N(x)\longrightarrow0\quad\text{a.e.}     \tag{3}
$$
常数只用工作区间、位移及力界。可对所有 $N$ 取同一子列。特别对每个 $1$-Lipschitz 函数 $h$，
$$
        \left|\int h\,d\nu_x-\int h\,d\widehat\nu_{N,x}\right|
                                                    \le e_N(x).
$$
这里的逼近无需先证明真实荷载集中在可数条排序列上。

## 2. 切开大笔荷载

每排权重为 $\int_I Q_{mk}$。从下向上，遇累计权重第一次达到 $j/N$ 就选中那一排，$j=1,2,\ldots$，同排多次只选一次。合计 $O(N)$ 个。任意夹在相邻表排间的开排段 $K=(a,b)$ 权重至多 $1/N$，再增加表排仍成立。令
$$
            q_K(x)=\mu_{ab,x}([0,1]).
$$
内点有
$$
                \int_I q_K\le1/N,\qquad |Dq_K|\le 2\beta\Lambda .
                                                                    \tag{4}
$$
为证导数界，对开排段全部排作水平平衡，乘 $s$ 及任意光滑紧支 $\phi(x)$。内部横步给 $\int q_K\phi'/\beta$。内斜步的测试变化乘荷载合计 $O(\|\phi'\|_\infty\#K/m)=o(1)$。两排隙上按竖力计水平分力乘 $s$ 为 $\varepsilon+O(g)$ 倍，两口的竖力都弱收敛到 $\Lambda$，故得 (4)。此处只用极限中的 BV 界。没有断言任意多排的逐格横荷载和一致收敛。

所以对 $x$ 为所用极限的共同 Lebesgue 点，$[x-r,x+r]\subset I$，
$$
   \max_K q_K(x)\le \frac{1}{2r N}+2\beta\Lambda([x-r,x+r]).      \tag{5}
$$
无开段时取零。在非原子点先 $N\to\infty$ 再 $r\downarrow0$，右边可任意小。对 $dx$ 积分，第二项至多 $4\beta r\|\Lambda\|$，两端用 $C_0$ 补回。取 $r=N^{-1/2}$（小 $N$ 另增常数）即可得 $L^1$ 界。

## 3. 夹住一弦内的所有真实横移

固定一弦 $[a,b]$。对几乎每个 $x$，令 $d_{ab}(x)=V_b(x)-V_a(x)$，则
$$
        \limsup_m\ \max_{a<k<b}|u_{mk}(x)-U_a(x)|
                                                  \le d_{ab}(x). \tag{6}
$$
以下空段不需验证。先在任一固定内区间 $J$ 上作平均，平均记作横线。由从 $a$ 到 $k$ 的两种同号斜路，
$$
          |\overline u_{mk}-\overline u_{ma}|
                   \le \overline v_{mk}-\overline v_{ma}+o(1).
$$
横向平移距离至多 $(b-a)/(2m)$ 加两格，在固定区间积分的端误差一致趋零，格胞选择差也包括在内；斜步误差至多 $C g(b-a)$。由 $k$ 到 $b$ 同理，故右边可换成 $\overline v_{mb}-\overline v_{ma}+o(1)$。对全部 $k$ 同时成立。

上界用 $J=[x+\eta,x+2\eta]$，因为 $u_{mk}(x)\le\overline u_{mk}+C(\eta+1/m)$。下界用左边相应区间。固定 $\eta$ 先取 $m$ 极限，表排的弱星收敛可对每个固定区间测试。再令 $\eta\to0$，取 $U_a,V_a,V_b$ 的 Lebesgue 点，得 (6)。这里的最大值可以来自依赖 $x$ 的排，不能直接用 (2) 代替此步。

## 4. 耦合

固定 $N$，对每个开排段同时记真实 $u_{mk}$ 和系数 $\theta$，取带 $dx\,Q_{mk}$ 的联合极限。各表排的真实标记已经由强收敛给出。开段的插值距 $U_a$ 至多 $d_{ab}$，由 (2)；真实读数亦然，由 (6)。严格地，先对
$$
                     (|u_{mk}-U_a|-d_{ab})_+
$$
乘 $Q_{mk}$ 在开段求和积分，(6)、(1) 及有界收敛给极限零。联合极限可读这些仅对 $x$ 可测的有界函数，因横边缘统一受 $C_0\,dx$ 控制，可先作 $L^1(dx)$ 连续逼近。于是联合极限给出的耦合在此段的代价至多 $2q_K d_{ab}$。由 (2) 望远镜，所有开段的 $d_{ab}$ 之和至多 $2B$。取
$$
                       e_N=4B\max_K q_K
$$
并用 (5)，即得 (3)。$\square$

**边界。** (6) 是 $dx$ 几乎处处的结论。在法向力原子位置不能按 (6) 读取一条斜路的实际横移。上面的定理控制标记横荷载及其空间分布导数的测试，后者只在取极限以后作分部求和。

# 连续开启的首项损失逐面守恒

沿用 [RightTiers](RightTiers.md) 的输入和层次。全局总功的各层份额见 [DyadicWork (3)](DyadicWork.md)。下面不用已知份额，而把每层分配到前图的各个面上。所得非负数可由**得分速度**或**该面内的角速度与压力**分别读出。第一个读数无须先选乘子极限。

## 1. 逐面结论

取 $v_i$ 为 $u=X(h)-X$ 的 Puiseux 展开在 $h^{p_i}$ 处的向量系数，$p_i=2^{-i}$，$1\le i\le k$，缺项取零。$f=f(0)$。对 $P\in\mathcal F_r,\ 0\le r<k$，置
$$
  v_i^P(x)=
  \begin{cases}
      v_i(x),&x\notin V_r\ \text{且站点归属 }P,\\
      0,&\text{其余}.
  \end{cases}
  \qquad
  \mathcal L(P)=-f\cdot v_k^P .
$$
这里 $x$ 表示站点。$\mathcal F_r$ 为带层号的面，同一个多边形在多层时按它所在的层读数。某行 $a$ 归属 $P$，记 $a\prec_r P$，指至少一个端点不在 $V_r$ 且该端点归属 $P$。贴墙行只看一个端点。两个端点都在 $V_r$ 的行不参与该层面分摊。

**定理 1**　$\mathcal L$ 从 $\mathcal L([0,\ell_0]^2)=A$ 开始，非负、按细分可加，且
$$
            \mathcal L(P)>0\quad\Longleftrightarrow\quad v_k^P\ne0 .
                                                                    \tag{1}
$$
对每个 $P\in\mathcal F_r$ 和每一层 $r<i\le k$，
$$
 \boxed{\quad
   \lim_{h\downarrow0}\frac{1}{2 h^\beta}
          \sum_{\substack{e\in N_i\\e\prec_r P}}
                      L_e(h)|D_eu|^2
            =2^{\,i-k-1}\mathcal L(P).
       \quad}                                                      \tag{2}
$$
在 $G$ 只对一列选取时沿该列取极限。正的首项必由 $N_i$ 中向量变化阶恰为 $p_i$ 的接触提供。没有把第 $i$ 层的所有荷载都当作这一精确量级。

另有逐个子面的**入射条件**。对任意子列，继续取子列使
$$
             W_{i,a}=\lim h^{2p_i-\beta} L_a(h)
                              \qquad(a\in N_i)                      \tag{3}
$$
同时存在。记 $d_{xy}=X_y-X_x$。当 $1\le i<k,\ Q\in\mathcal F_i$ 时，
$$
 \boxed{\quad
  2^{\,i-k}\mathcal L(Q)=
   \sum_{\substack{xy\in N_{i+1},\,x\in V_i,\,y\notin V_i\\
                                  xy\prec_i Q}}
                 W_{i+1,xy}\ d_{xy}\cdot v_i(x).
         \quad}                                                    \tag{4}
$$
若该面分得正损失，则至少有一个这样的**保留接触**，有 $W_{i+1,xy}>0$，$x\in V_i\setminus V_{i-1}$，而且 $d_{xy}\cdot v_i(x)>0$。该步由边界指向本站点所属的面，允许沿墙。不声称每个加数同号。

## 2. 速度可以怎样限制

由 RightTiers (4)，$v_i=0$ 在 $V_{i-1}$ 上。由 [RightTiers (2)](RightTiers.md) 的实支等式，
$$
 \begin{array}{ll}
 R_a v_i=0 & (a\in T_i),\\
 R_a v_i=-Q_a(v_{i+1}) &(a\in T_{i+1},\ i<k),\\
 R_a v_k=0 &(a\in G).
 \end{array}                                                       \tag{5}
$$
第一行读 $h^{p_i}$ 的系数，因为该行的向量差为 $O(h^{p_i})$，故二次项无贡献。第二行读同一次幂，但向量差此时可以从 $h^{p_{i+1}}$ 开始。第三行用全构型 $u=O(h^\beta)$，由论文 II 的尖锐性或 [JetRemainder (3)](JetRemainder.md) 换物理坐标得到。三行均用 $p_i<1$。

$v_k$ 在**全部起始接触和贴墙**上满足一阶非负条件，因为实支向前可行，墙位和间距的变化是 $O(h)$。对 $r<k$，在 $V_r$ 上 $v_k=0$。任一起始行限制到 $v_k^P$ 后，取值或为原值或为零，由 RightTiers 引理 2 后的面归属规则。因此 $v_k^P$ 仍满足全部非负条件。起点即使只是右迹最优者，也有固定间距的局部尖锐性，故 $-f\cdot v_k^P$ 非负且非零速度时为正。总值用得分的一阶展开。每次新进图的 $V_r$ 站点在 $r<k$ 时 $v_k$ 都为零，故可逐面相加。这就证明 (1)。

对 $i>r$ 的 $v_i^P$ 也有原行保留或归零的性质，但一般不要求它在所有起始行上非负。特别地 (5) 可在 $P$ 内的各行直接使用。若某行的两端均在 $V_r$，(5) 的第二行两侧都为零。

## 3. 每一层只与下一层交换首项功

按 RightTiers (4) 取 (3) 的任意共同极限。定义
$$
      q_i(P)=\sum_{\substack{e\in N_i\\e\prec_r P}}
                                W_{i,e} Q_e(v_i)\qquad(i>r).
$$
它就是 (2) 左边沿该列的极限，因为 $D_eu=h^{p_i}D_ev_i+o(h^{p_i})$ 对 $e\in N_i$ 成立。由 (5) 第二行，$i<k$ 时另有
$$
     q_{i+1}(P)=-\sum_{a\in N_{i+1}} W_{i+1,a} R_a v_i^P .          \tag{6}
$$

用 $v_i^P$ 测试 **RightTiers (2)** 的实支平衡，乘 $h^{p_i-\beta}$。

* $T_{i-1}$ 上连向量差都为零。$N_i$ 的线性行取零，方向修正项极限为 $2q_i(P)$。
* 当 $i<k$，$N_{i+1}$ 上的缩放正是 (3) 的缩放，方向修正趋零，线性部分极限为 $-q_{i+1}(P)$。$T_{i+1}$ 外的总乘子缩放后为 $O(h^{p_i-p_{i+1}})$。体力项也趋零。
* 当 $i=k$，$G\setminus T_k$ 上的力有界，线性行由 (5) 末行取零，方向修正趋零。体力项极限为 $-\mathcal L(P)$。

于是
$$
           2q_i(P)=q_{i+1}(P)\quad(r<i<k),\qquad
           2q_k(P)=\mathcal L(P).
$$
所得各值与所取子列无关，证明 (2)。取 $r=0$ 重得全部份额，和为 $(1-\beta)A$。由 RightTiers (5) 及支的功恒等式，剩余墙缩短的首项是 $\beta A$。

现在取 $Q\in\mathcal F_i$。此时不能把 $v_i$ 限制在该子面就用 (6)，因为它在 $V_i$ 上未必为零。直接在 $q_{i+1}(Q)$ 用 (5) 的第二行，得到
$$
        q_{i+1}(Q)=-\sum_{\substack{a\in N_{i+1}\\a\prec_i Q}}
                                       W_{i+1,a}R_a v_i .          \tag{7}
$$
在 $V_i$ 以外的各点，$W_{i+1}$ 单独平衡。只须在那里用单点速度测试实支平衡，乘 $h^{p_i-\beta}$，旧行不存在，体力和后续层消失。故 (7) 里可把 $V_i$ 外的速度全部改为零，包括新点上的墙项。一条从 $x\in V_i$ 指到面中 $y\notin V_i$ 的边给出 $W_{i+1,xy}d_{xy}\cdot v_i(x)$。由 (2) 得 (4)。$V_{i-1}$ 上 $v_i=0$，故正贡献只能来自新点。$\square$

## 4. 接触图的必要条件

从任一 $v_k(x)\ne0$ 的站点出发，在第 $0,\ldots,k-1$ 层依次取它所在的面。由 (1)–(4)，对这**同一列嵌套面**，每次向内的细分都要有正功，并且经过非零边界速度和一条向内接触传递。更精确地说，每个 $i=1,\ldots,k$，第 $i-1$ 层的这个面中有一条 $N_i$ 接触，$W_{i,e}>0,\ D_ev_i\ne0$。第 $i$ 层如不是末层，下一份功必从其中某个新点按 (4) 传给子面。两处选到的边无需相邻。

这与 [NestedFaces](NestedFaces.md) 的正向删除不同。后者从全部起始行出发，画越来越大的面。这里先选**右侧实际保持**的行，逐次加边，且每个有首项运动的面都要通过检验。没有假定两种图恰好相同。对起点右侧无限斜率的连续下折，这些约束作用在取得右迹的某个闭值全局最优者上。对真跳也适用于右侧较低的起点，不能将其移到跳前较高的构型上。

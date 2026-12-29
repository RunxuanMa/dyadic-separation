# 从实际门槛的反函数选取整数

在一段取值有正长度的第一层上，固定一个网格，用右侧较大孔的有界亏损给原点数深窗内部作比较。不需要假定极限容量严格单调、绝对连续或导数非零。

## 1. 选取和得分估计

沿用 [FiniteProfile](FiniteProfile.md) 的 $L,e_n,h_0=C_Hm^{-1/9}$。在 [ThresholdMotion (1)](ThresholdMotion.md) 的显式带上工作，也可取任何符合该文 §1 且 $\Theta(R)$ 取值非退化的带。令 $J$ 是其取值内部的非退化紧区间，取更大的一个 $J'$ 仍在内部。只要能量范围稍扩后仍满足这些条件，就可把 $J$ 选得任意小。

**定理 1**　存在 $h_*,x_*,c,C>0$ 使每个充分大网格、每个 $h_0\le h\le h_*$ 都有至少 $c/h$ 组互不相交的连续整数，每组至少 $c m^2h^2$ 个，满足以下估计。不同组的 $e_n$ 相距至少 $10h$，所有 $e_n\in J'$。同一批整数各自对**所有** $Ch\le x\le x_*$ 都有
$$
      c\sqrt m\,x^{9/2}
        \le D_n(e_n+x)\le D_n^+(e_n+x)
                                      \le C\sqrt m\,x^2 .          \tag{1}
$$
$h=h_0$ 时合计至少 $c m^{17/9}$ 个点数。若取固定小 $h$ 就有正比例，但常数下界与 $h$ 有关。

**证明。** 按支撑值 $R_i$ 从小到大排列整数，取
$$
                G(y)=\min\{R_i:i\in N_m,\ e_i\ge y\}
                         \qquad (y\in J').
$$
由 FiniteProfile (1) 及端点余量，最左点不合格，最右点合格。$G$ 非减且左连续，变差有固定上界。若 $R_j=G(y)$，则在其前一格 $e_i<y$。相邻间距 $\asymp m^{-2}$ 及 FiniteProfile (5) 给
$$
                         y\le e_j\le y+C_2h_0 .                    \tag{2}
$$
无须 $e_i$ 本身单调。

存在固定 $M$ 和 $s_*>0$，使至少 $|J|/2$ 长度的 $y\in J$ 同时满足
$$
          0\le G(y+s+)-G(y)\le M s\qquad(0<s\le s_*).             \tag{3}
$$
取 $s_*$ 小于两侧余量。对右连续版 $G(\cdot+)$ 所定的测度，上式左端为 $[y,y+s]$ 的质量。由一维极大不等式，右端有一次失败的 $y$ 的长度至多 $C\operatorname{Var}(G)/M$，故可固定 $M$。若 $G$ 为阶梯函数，此步也只需对原子质量用三倍覆盖。

对这些 $y$，在 $G(y)$ 处选一组满足 $|R_n-G(y)|\le h^2$ 的整数，取带内全部这样的点。由相邻间隔界，至少有 $c m^2 h^2$ 个，且由 (2) 和 FiniteProfile (5)，$|e_n-y|\le C_3 h$。先取 $h_*$ 充分小，再在好 $y$ 中选间隔 $(2C_3+11)h$ 的极大子集即得到所需各组。

对任一组，令 $R_j=G(y+2x)$。则 $e_j\ge y+2x\ge e_n+x+h_0$，并且 $R_j-R_n\le 2Mx+h^2$，这里增大 $C$ 并减小 $x_*$。由 FiniteProfile (3)，
$$
              D_n^+(e_n+x)\le D_n^+(e_j-h_0)
                        \le C(1+\sqrt m\,(2Mx+h^2)^2).
$$
加性常数可吸收。下界由 FiniteProfile (2) 给出。$\square$

## 2. 不舍弃支撑增量

还能保留局部反函数。在每组的同一个 $y$ 上，定义
$$
            d_s=G(y+s)-R_n,\qquad d_s^+=G(y+s+)-R_n .
$$
则增大 $C$ 和减小 $x_*$ 后，对 $Ch\le s\le x_*$，
$$
 \begin{split}
        c s^2&\le d_s\le d_s^+\le C s,\\
   D_n^+(e_n+s/2)&\le C\sqrt m\,d_s^2,\\
   D_n(e_n+2s)&\ge c\sqrt m\,(s d_s^+)^{3/2}.                     \tag{4}
 \end{split}
$$
右端刻意用了相反的两个迹。$G$ 的跳幅表示实际门槛跳过一段支撑值，与得分真跳不同。

**证明。** 若 $R_j=G(y+s)$，$e_j-e_n\ge s-C_3h$。由 FiniteProfile (5) 得 $|R_j-R_n|\gtrsim s^2$，且 $R_j\ge G(y)\ge R_n-h^2$，所以只能取正号。上界由 (3)，第二式同 (1)。在中间的支撑值区间选 $i$ 使
$$
                   d_s^+/3\le R_i-R_n\le 2d_s^+/3 .
$$
由 $R_i<G(y+s+)$ 有 $e_i\le y+s$。取 [DeepRepair (1)](DeepRepair.md) 的 $\epsilon=a s,\ r=b d_s^+$，$a,b>0$ 为充分小的固定数。确实，若第一行用 $c_4,C_4$，可先取 $b=a/(100(1+C_4))$，再取 $a$ 充分小使 $a^2\le b c_4,\ 5\cdot10^5a<1/4$。则 $\epsilon^2\le r\le\epsilon$，且 $12r$ 留有固定比例余量。源孔实际支撑修正 $O(m^{-3})$ 不影响此判断。有 $as\ge m^{-1/6}$。若源 $n$ 在 $e_n+2s$ 的闭亏损满足修补上界，将得到目标 $i$ 在 $y+s$ 以上仍有 $D_i^+\le C<L$，矛盾。$s\ge C h_0$ 保证可吸收固定误差。$\square$

## 3. 量词

若同一 $y$ 及其附近平衡地给出 $c s\le d_s\le C s$，则 (4) 给出三次幂下界和二次幂上界。本文没有在正比例的整数上证明这种双边导数界。特别是 FiniteProfile 定理 1 所舍弃的 $\eta |N_m|$ 个整数，完全可能包含这里 $h\to0$ 时的全部选点。本篇不对相交规模作额外假定。

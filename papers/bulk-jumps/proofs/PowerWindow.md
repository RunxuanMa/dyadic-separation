# 第一层的幂次窄窗和实际连续损失

这里在 [WindowSum](WindowSum.md) 的开窗中再取一个开子窗。不需要知道实数表容量随表宽增加的收敛速度。定位所用的是同一 $n$ 的真实全局闭值，结论没有提供可预先算出的临界值展开。

## 1. 开窗

使用 WindowSum 定理 1 的小正孔紧带，并设 $c_0\le mg\le .51$。在该文 (4) 使用 $A=3$ 的窗口中取 $u,v$，即使 $b$ 在许可范围内随 $n,m$ 调整也可以。写
$$
   t_m(E)=(m-Eg^2/2)^{-1},\qquad
   D(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n,\qquad
   \epsilon_m=C_1 m^{-1/10}
$$
其中 $C_1$ 来自 [RowRepair](RowRepair.md)。注意 $D$ 不取正部，且参照分数固定。另用 $D^+$ 记右极限。

**定理 1**　对充分大的 $m$ 和带内每个整数 $n$，存在
$$
       u<u'<v'<v,\qquad v'-u'=3\epsilon_m ,
$$
使得
$$
 \begin{aligned}
          D^+(u'+\epsilon_m)&\le C,\\
                    D(v')&>\tfrac12 m^{1/1000}.
 \end{aligned}                                                    \tag{1}
$$
因而 $I'=(t_m(u'),t_m(v'))$ 的宽度为 $\asymp m^{-4-1/10}$，并有
$$
   \boxed{\quad
          F_n^+(t_m(u'))-F_n(t_m(v'))
           =\int_{I'}-F_n'(t)\,dt+
              \sum_{t\in I'}[F_n(t)-F_n^+(t)]
           \ge n(\tfrac12 m^{1/1000}-C).\quad}                    \tag{2}
$$
每个 $I'$ 内有真跳或连续下折。窗的归一化能量收缩到 $\Theta(R_0(b_{mn}))$，小正孔面积紧带足够靠近零时在 $(1.29130,1.29600)$。这包括正 Pell 网格上的整带 $\Theta(m^2)$ 个整数。

**证明。** 令 $L=\log(2m)$。由 [FiniteBridge (1)](FiniteBridge.md) 和 [UniformWindows (3)](UniformWindows.md)，$D^+(u+L^{-3})\le C$，$D(v-L^{-3}/2)>m^{1/1000}$。后者用第一式的逆否，例如取 $\beta=1/4$，因为该处的能量仍严格大于 $\Theta_m(R)+L^{-3}$。置
$$
        e=\sup\{E\in[u,v]: D(E)\le m^{1/1000}/2\}.
$$
$D$ 非减，由紧性左连续，故 $D(e)\le m^{1/1000}/2$。$e$ 距两端至少 $L^{-3}/2$。$d_{\rm cl}(e)\le m^{1/1000}$，因为参照分数改动除以 $n$ 是 $O(1/m)$，而 $d$ 只再加一并对差额取正部。由 RowRepair (1) 得 $D^+(e-\epsilon_m)\le C$。取
$$
                   u'=e-2\epsilon_m,\qquad v'=e+\epsilon_m .
$$
即得 (1)，因 $2\epsilon_m=o(L^{-3})$。特别地，即使在 $e$ 本身发生跳跃，它也是子窗内点。用 UniformWindows (1)，从左闭右开式减去左端跳幅，得到 (2)，两端均不计。间距与能量的换元导数为 $g^2/(2\ell^2)$。初始三分之一能量上的得分下降为 $O(n)$，由全局带权上界和 (1) 得到。由凸函数割线次序和论文 II 的分段结论，开窗内至少有一次联合事件，论证与 WindowSum 相同。$\square$

## 2. 归一化损失测度

记 $J=(u',v')$，$p=-t F'_n(t)/n^2$。对正则点的可测子集 $U\subset J$，令
$$
     \mu(U)=\frac1n\int_{t_m(U)}-F_n'(t)\,dt
         =\int_U\frac{ng^2}{2\ell}\,p(E)\,dE .
$$
对整窗按此式只计连续损失。固定 $0<\eta<1/10$，于是
$$
       \boxed{\quad
       \mu\{E\in J:p(E)\le m^{11/10-\eta}\}\le C m^{-\eta}.\quad} \tag{3}
$$
这对整带逐个成立，无密度例外，因 $ng^2/(2\ell)\asymp1/m$。若 $J$ 内无真跳，$D$ 在开窗连续，取 $D^+(u')$ 和 $D(v')$ 补两端。对任一固定 $B>0$，先升高 $B$ 个单位的正则部分有 $\mu$ 质量 $B$。在这部分，$d$ 一致有界。由 (3)，除 $O(m^{-\eta})$ 的质量，所需压力超过 $m^{11/10-\eta}$。更一般地，整窗内位于所述低压区的下降已至多 $O(n m^{-\eta})$。

给出一条相应的两种必要条件。令 $\mathcal W_0$ 为 [TipWork (1)](TipWork.md) 用最小水平流计的功，$U_\delta$ 是两个孔尖的固定 $\delta$ 邻域之并。对上述无跳假设下的前 $B$ 单位，固定 $0<\eta<1/20$，在
$$
                         B_y\le m^{1/10-2\eta}                     \tag{4}
$$
的部分，除去 $\mu$ 质量 $O(m^{-\eta})$ 后一致有
$$
                 \frac{\mathcal W_0(U_\delta)}{2\sigma p}
                                     =1+o(1) .                    \tag{5}
$$
确实，余下 $p>m^{11/10-\eta}$，认定轴序后 $B_x=p+O(1+B_y)$。由 IntegerPaths (1)，$|p-\sum r_P|\le C m(1+B_y)=o(p)$。由 TipWork (2)，孔尖外功除以 $\sigma p$ 至多
$$
         C_{\delta,B}\big(
                 m L^{3/4}(1+B_y)/p+L/m\big)=o(1).
$$
常数在固定正孔紧带上可统一，变动的孔尖用反例子列和极限孔尖的稍小邻域即可。得 (5)。

(3) 和 (5) 将原来的对数门槛换成幂次门槛。但 [PowerPressure (4)](PowerPressure.md) 仍允许有界 $B_y$ 下达到此门槛。还没有排除任一高压机制，也没有给 $J(n)$ 的新下界。

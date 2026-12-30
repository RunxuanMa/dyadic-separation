# 用实际荷载消去离格分量内部的未知量

这里得到一个只需解**标量线性方程**的负功必要条件。它能逐对找出压短的外部格锚，且不要求分量内有一条相应的直线接触链。在直径适用的范围内，还有一个只用接触图、真实荷载和格锚整数坐标的严格二次型检验。大直径时给出带小附加项的版本。

## 1. 消去内部点

在 [WorkRoutes 定理 1](WorkRoutes.md) 中取正荷载分量 $C$，门槛为 $h$，所有与 $C$ 有正荷载边的外点组成 $A$。只保留至少一端在 $C$ 的正荷载边，写 $L=\sum l_{ij}$，$L_\partial$ 为其中穿过 $C,A$ 的边权和。沿用
$$
 b_i=\sum_j l_{ij}(X_j-X_i)\quad(i\in C),\quad
 v_i=X_i-p_i,\qquad e_i=|v_i|,\qquad
 Q= \sum_{ij}l_{ij}\big[(X_j-X_i)\cdot(p_j-p_i)-1\big].
$$
内部量 $b_i$ 要用**删边后的图**。对指定半径 $R_i\ge e_i$ 写
$$
   \Phi=\sum_{i\in C}|b_i|R_i,\qquad B=Q-\Phi .
$$
先取 $B>0$。由 WorkRoutes (4) 有 $A\ne\varnothing$，$e_i>h$ 于 $C$，$e_a\le h$ 于 $A$。

对任意标量或向量边值 $Y_A$，记 $\mathcal P Y_A$ 为内点调和延拓，即使
$$
           \mathcal E(Y)=\sum_{ij} l_{ij}|Y_j-Y_i|^2
$$
最小的延拓。每个内点是其邻点按 $l_{ij}$ 加权的平均。正荷载连通及边界非空给唯一性。记相应的双线性形式为 $\mathcal E(Y,V)$。有只由图和荷载决定的 $K_{ab}\ge0$，使得
$$
       \mathcal E(Y,\mathcal P V_A)
                  =\sum_{a<b\ {\rm in}\ A}K_{ab}(Y_b-Y_a)\cdot(V_b-V_a).
                                                                    \tag{1}
$$
其中 $Y$ 在内部**任取**。先用调和方程在内点消去 $Y-\mathcal P Y_A$，再逐点取加权平均消元。某点周围边权为 $w_j$ 时，消去后在每对相异邻点间增加 $w_iw_j/\sum w_j$，平行边相加。这就是 (1)，无需选择电流路径。写 $P_{ab}=p_b-p_a,\ X_{ab}=X_b-X_a$。

**定理 1**　若 $R_i\ge e_i+h$ 于 $C$，则
$$
 \boxed{\quad
    2 B \ \le\ \sum_{a<b} K_{ab}
                \big(|P_{ab}|^2-|X_{ab}|^2-|v_b-v_a|^2\big).
       \quad}                                                       \tag{2}
$$
若取 $R_i=\min(1,m^{.09}e_i)$，对充分大网格此假设自动成立，因为 $e_i+h\le1/\sqrt3+1/3<1$ 和 $h<e_i$。因而对 [WorkRoutes (7)](WorkRoutes.md) 的嵌套选择，在**每一层**都可取被选分量的质量 $\mu(C)$ 作为 (2) 中 $B$ 的下界。

**证明。** 写 $V=\mathcal P v_A$，则 $|V_i|\le h$。用内点求和分部得
$$
       Q=-\mathcal E(X,V)+\sum_{i\in C} b_i\cdot(v_i-V_i).
$$
后一项至多 $\Phi$。在 (1) 代入 $P_{ab}=X_{ab}-(v_b-v_a)$，即得 (2)。$\square$

若一对锚给正贡献，则 $P_{ab}\cdot X_{ab}>|X_{ab}|^2$，特别地 $|X_{ab}|<|P_{ab}|$。因此 $|P_{ab}|^2\ge3$，这里用到了实际分离和格距。凡能沿平行于 $P_{ab}$ 的完整格段连接两锚，相邻格位的实际误差又很小，还可用下列定量上界。设 $P_{ab}=ku$，$u$ 为单位格步，沿段 $a=x_0,\ldots,x_k=b$ 均有对应站点，则
$$
     |P_{ab}|^2-|X_{ab}|^2-|v_b-v_a|^2
       \ \le\ k\sum_{j=1}^{k}|v_{x_j}-v_{x_{j-1}}|^2-2|v_b-v_a|^2 .
                                                                    \tag{3}
$$
因为分离给 $2u\cdot\Delta v\ge-|\Delta v|^2$。这一步可以使用**没有荷载或不接触**的格邻，但须有不同的实际站点。

## 2. 不带实际角度的二次型

仍用同一张图。设 $Y=\mathcal P X_A,\ Z=\mathcal P p_A$，记 $r$ 为 $C\cup A$ 的实际直径加二。令
$$
 \mathcal D=\sum_{a<b}K_{ab}|P_{ab}|^2-L,\qquad
             H=\mathcal E(X-Y).
$$
调和延拓的正交性给 $L=\mathcal E(Y)+H$。因此有精确等式
$$
 \mathcal D=
  2Q-2\sum_{i\in C} b_i\cdot(v_i-V_i)
                 +\mathcal E(V)-H,\qquad
   0\le H\le r\sum_{i\in C}|b_i|,\quad
              \mathcal E(V)\le h^2 L_\partial .                 \tag{4}
$$
对 $H$，用 $\mathcal E(X,X-Y)=-\sum_{i\in C} b_i\cdot(X_i-Y_i)$，以及 $Y_i$ 在锚点实际凸包内。对 $V$ 取内部全零的试探延拓。

**推论 2**　若 $R_i\ge r$ 于 $C$，则
$$
 \boxed{\quad
    \mathcal D\ge 2B+\mathcal E(Z-X)>0,\qquad
              \mathcal E(Z-X)\le h^2 L_\partial+r\sum_{i\in C}|b_i| .
        \quad}                                                      \tag{5}
$$
**证明。** 对任意 $Z$ 满足 $Z_A=p_A$，展开得
$$
      \mathcal E(Z)-L=
           2Q-2\sum_{i\in C} b_i\cdot(Z_i-p_i)+\mathcal E(Z-X).
                                                                    \tag{6}
$$
取调和的 $Z$，由凸包有 $|Z_i-p_i|\le r$。另一方面 $Z-X=-V-(X-Y)$，两项能量正交，故 (4) 给第二式。$\square$

这时 $l_{ij}(Z_j-Z_i)$ 在每个内部点严格平衡，且 (5) 限制其相对实际接触力的偏差。它是由同一批荷载构成的弹簧平衡。边向量在新位置上计算，长度不必为一。**没有**得出原坐标上的非负自应力。

(5) 的左式只读整数格坐标和边权。它还排除了只要求边长平方的加权总和不超过 $L$ 的延拓，不需要所有边长分别不超过一。实际计算中，得知 $H$ 比直径界更小时可用 (4)。例如 $R_i\ge e_i+h$ 且 $H<B$ 已能推出 $\mathcal D>B$。

## 3. 大直径时允许加很轻的边

对 $i\in C$ 取 $\omega_i=|b_i|/R_i$，$b_i=0$ 取零。使用
$$
  \mathcal D_*=\min_{Z_A=p_A}
       \left(\mathcal E(Z)+\sum_{i\in C}\omega_i|Z_i-p_i|^2\right)-L .
$$
这是同一个消元计算。在每个非零 $\omega_i$ 的位置增加一个有自己编号的端点，赋格坐标 $p_i$，用边权 $\omega_i$ 连到 $i$ 即可。不同编号的给定坐标可以相同。令 $Z$ 现在表示此处的极小点。对任意 $R_i\ge e_i$ 有
$$
 \boxed{\quad
     \mathcal D_*=2B+\Phi+\mathcal E(Z-X)+
        \sum_{\omega_i>0}\omega_i
                   |Z_i-p_i-b_i/\omega_i|^2 .
    \quad}                                                         \tag{7}
$$
最后两个非负项的和至多
$$
                      h^2 L_\partial+4\Phi .                     \tag{8}
$$
事实上 (6) 配方直接给等式。右边最后两项的极小化可取 $Z_i=X_i$ 于 $C$ 作比较，给 (8)。同样的等式还说明新增端点的实际参考位置可取 $X_i-b_i/\omega_i$，则真实旧点和这些新端点已经在旧内部点满足精确的弹簧平衡。新增边完全是计算工具。

### 深窗中的量级

用 WorkRoutes 推论 2，先不作另删边，仍可去掉自由边块。对 $h\ge m^{-.09}$，取原来的 $R_i=\min(1,m^{.09}e_i)$。对所有两两不交的被选分量合计，新增边权 $\sum\omega_i=\sum |b_i|\le o(g)$，用的是同一次体力及跨块误差。因而 (7) 给出一组只有 $o(g)$ 新边权的检验。这里没有仅凭边权少就丢掉新边。这些端点间的格距可能很大。

要在六个 $C_0m^{-.01}$ 邻域外使用 (5)，把 WorkRoutes 的 $R_i$ 改成**不截顶**的 $m^{.09} e_i$。定理 1 及推论 2 仍适用，其证明中 $\varepsilon$ 的体力及 ArcWork 界均未截顶。另删的总荷载如为 $o(g m^{-.09})$，误差仍是 $o(g)$。取门槛 $h=m^{-.05}$。如果被选分量的非锚点全避开六个邻域，则 $r\le C m^{.021}$。这是 [MovingDisks (1)](MovingDisks.md) 在余量 $b m^{-.02}$ 上的覆盖，沿接触链把半径至少一的盘放大两倍连起来，邻锚只再加一。因 $R_i\ge m^{.04}$，可用 (5)。对靠近切点的分量也只需检查实际 $r\le m^{.04}$。对大直径分量没有删掉 (4) 的 $H$。

## 4. 逐点消元时分叉的费用

给 (5) 加一个不需要建立稠密边界矩阵的中途上界。初始所有边长记为一。依任意次序消去内部点。周围边权 $w_j$，记录长度 $t_j$ 表示一条实际接触路径的步数。新边权仍为 $w_iw_j/W$，长度记为 $t_i+t_j$，$W=\sum w_j$。合并平行边时保留最短的记录长度。写
$$
             P_j=w_jt_j,\qquad
             \beta=\frac{(\sum P_j)^2-2\sum P_j^2}{W}.
$$
每步消元使当前的权乘长度平方和改变 $\beta$，另扣平行边合并时的减少量。这由展开 $\sum_{i<j}w_i w_j(t_i+t_j)^2/W$ 即得。一步或两步出边均有 $\beta\le0$。最终边的长度记为 $t_{ab}$。若 $4h(r+h)<1$，则 $|P_{ab}|\le t_{ab}$，因为否则
$$
    1\le |P_{ab}|^2-t_{ab}^2\le |P_{ab}|^2-|X_{ab}|^2
                          \le4h(r+h),
$$
其中用到格距的平方和步数的平方都是整数。故
$$
   \mathcal D=\sum_{\rm 消元}\beta
       -\sum_{\rm 合并}\mathrm{减少量}
       -\sum_{a<b} K_{ab}(t_{ab}^2-|P_{ab}|^2)
                     \le\sum_{\rm 消元}(\beta)_+ .               \tag{9}
$$
最后一项的每个非零差至少为一。这个检验对**每种**消元次序成立。特别当 (5) 适用时，任何次序的正分叉费用都至少为 $2B$。它限制的是各方向实际荷载与步数的乘积，不是单独数三价点。

以上结论仍允许第一深窗内出现既有接续增高又有上述压短端点的正则最优者。要把这些检验用于真跳，还须控制允许的荷载或连续运动。
[有理核验](../certificates/terminal_energy.py) 对十六张加权网的 1920 个消元次序检验边界矩阵和 (9) 的长度费用恒等式。另将原网的 (1)、(4)、(6) 和带附加边的 (7) 逐项对照。该计算不使用深窗的极限假设。

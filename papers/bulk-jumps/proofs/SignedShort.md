# 短夹层中扣除每排的恒定水平力

在 [ColumnCollapse](ColumnCollapse.md) 的同一内矩形取任一批**整个工作区及缓冲内都干净**的相邻链夹层。各层排数差 $h=q-p\le K$，$R_s=\sum h$。位置按物理坐标，位移写作 $w_i=(u_i,v_i)$，模至多 $A$。取 $\phi=\psi^2$，$0\le\psi\le1$，$\psi$ 支撑在核心，Lipschitz 常数至多 $C/U$。令 $S$ 为所取闭层的格邻位移一阶差绝对值和。允许在 $S$ 中换用整个矩形的相应上界。

**定理 1**　在同样的非负平衡下，
$$
       \boxed{\displaystyle
        \sum G^V_\phi
          \le C\left(A+R_s\sigma+\frac{K S}{U}\right) Z'
                          + C\frac{R_s A^2}U Y .}                 \tag{1}
$$
中间的 $K S$ 也可换为 $\sum h S_{pq}$，其中 $S_{pq}$ 只计相应闭层。$A$ 前没有乘所选夹层数。

**证明。** 每层只看开部内边和开部到端链的边，不看端链自身横步。对边 $i\to j$ 写 $d_e=X_j-X_i,\ \Delta w=w_j-w_i$，两端平均用横线。实际单位接触也是格邻，故 $d_e\cdot\Delta w=|\Delta w|^2/2$。记 $b_i$ 为这些边从点 $i$ 指向另一端的单位向量乘荷载后之和。取支撑的固定缓冲，双端测试得
$$
     \sum_i\phi_i b_i\cdot w_i
        =-\sum_e l_e\bar\phi\,|\Delta w|^2/2
                        -\sum_e l_e\Delta\phi\, d_e\cdot\bar w.   \tag{2}
$$
开部 $b_i=f_i$，体力费用合计至多 $A(Z'-Z)$。两端的竖向项给 $G_\phi^V$，横向项按链端 $|u_i|\le\sigma$ 和两口荷载和 $\le C Z$，合计 $C R_s\sigma Z$。斜边的截断项合计 $C(R_s/U) A Z$，因为每两排间有一条共同的实际横截线，斜边竖投影模至少 $1/2$。

对向右水平步，$d_{e,y}=\Delta v$。由 $|\Delta\phi|\le C\sqrt{\bar\phi}/U$，(2) 中的水平步竖向交叉项用本边第一项吸收，只剩 $C(A/U)^2\sum_{\rm hor}l_e$。对每一层按 [SignedPorts (5)](SignedPorts.md) 在竖截线上积分，$d_{e,x}\ge 1/2$，所余合计至多 $C(R_s A^2/U)Y$。所用截线不包括两条端链的横步，这一点使右边只出现 $Y$。

剩下每个开排的
$$
                         -\sum_e q_e\Delta\phi\,\bar u ,
                         \qquad q_e=l_e d_{e,x}.
$$
取覆盖支撑及两侧缓冲的连续格横步区间，在无接触处补 $q_e=0$。令 $q_0$ 为本排此段的最小值。由行内水平平衡，$0\le q_e-q_0\le C Z'$，因为从最小处走到任一步的变化只需计本排体力和两侧斜边。恒定部分给
$$
                 -q_0\sum_e\Delta\phi\,\bar u
                         = q_0\sum_e\bar\phi\,\Delta u\le0 .      \tag{3}
$$
确实若 $q_0>0$，则段中每步都是水平接触，$\Delta u=d_{e,x}-1\le0$。这里用 $\phi$ 在段两端为零，未把缺接触处视作接触。

其余部分至多 $C Z'/U$ 乘所有相关开排上的 $\sum|u_i|$。从每个点交替斜向走到下端链，末点 $|u|\le\sigma$。同行各点所走的平移路径逐步互不重叠，每条格边在本层合计至多使用 $h$ 次。路径始终在工作区，允许用无接触的格邻。因此
$$
                \sum_{\rm rows,\ points}|u_i|
                     \le C\left(UR_s\sigma+\sum h S_{pq}\right).
$$
代回 (2) 即得 (1)。$\square$

(3) 的符号只用真实单位接触和非负荷载。若直接把每排的最大水平力付给 $|u|$，对 $Y/Z'$ 很大的情况就会损失这个改进。

# 任意缓斜截线和二维 Lipschitz 扰动

沿用 [LocalFlux](LocalFlux.md) 和 [FreeLayers](FreeLayers.md)。取 $\Lambda,A,B,h,Y_0,Y,\mathcal U,E_p$ 如 LocalFlux §1。写 $e(P)=\operatorname{dist}(P,\Lambda)$，$E=\sum_{P\in A}e(P)$。读数线 $y=r(x)$ 的 Lipschitz 常数为 $\lambda$。$D,M,L_s$ 同 FreeLayers。凸正部记为 $z_+=\max(z,0)$。先证明
$$
 \mathcal V(r)=
    \sum_{p\in B}(r(x_p)-y_p)_+-\sum_{P\in A}(r(x_P)-y_P)
                         \ \ge\ cE-C M .                          \tag{1}
$$
这是**带符号**的第二个和。不会把 $A$ 中在截线以上的点免费移到截线。随后将两边的 $r(x)-y$ 同时换为有小二维 Lipschitz 扰动的函数。所有常数绝对，以下 $\lambda$ 只需小于某个正的绝对常数，不随点团大小而变。

## 1. 给最后一排留出正权

置 $w_j(x)=[r(x)-j]_0^1$，方括号表示截入 $[0,1]$。以纵深整数为节点，$(r(x)-y)_+$ 的分段线性插值正是 $\sum_j w_j(x)f_j(y)$。固定 $y$ 时在 $j\to+\infty$ 一端 $w_j$ 为零，在 $j\to-\infty$ 一端 $f_j$ 为零。记
$$
 T=\sum_{P\in A}
     \left(\sum_j w_j(x_P) f_j(y_P) - (r(x_P)-y_P)\right).
$$
每项非负，且
$$
                    \mathcal V(r)=\sum_j D_j(w_j)+T .              \tag{2}
$$

称 $p\in\Lambda$ 空缺，若它距 $Y_0$ 至少 $.001$。否则和唯一的近点配对。配对总距离至多 $E$，因为所有不在 $A$ 的 $Y_0$ 点已在格上。用空缺作如下有意保留。固定 $0<\delta<.01$，先不依赖 $\lambda$ 取值。将 $w_j=\phi_j+\chi_j$，其中 $u=r(x)-j$，
$$
 \chi_j(x)=
 \begin{cases}
  \min(\delta,u_+),&u\le .6,\\
  \delta(1-u)/.4,& .6\le u\le1,\\
  0,&u\ge1 .
 \end{cases}
$$
两权都非负且 Lipschitz 常数至多 $2\lambda$。记
$$
 U=\sum_{p\ \text{空缺}}\chi_{y_p}(x_p).
$$
有
$$
 \sum_j D_j(\chi_j)\ge U-C(\delta+\lambda)E,\qquad
 L_{\delta/2}\le L_{.4}+E+2U/\delta+M.                            \tag{3}
$$

确实，直接在 $\Lambda,Y_0$ 两边比较。每个空缺 $p$ 至少给出所记的那一项。近配点的 $f_j$ 及 $\chi_j$ 两项误差至多以 $(\delta+\lambda)$ 乘配距计，每一对只涉及有界多个 $j$。其余未配的 $Y_0$ 点都在 $A$，$e(P)\ge.001$，也只须付 $C\delta E$。这给第一式。对纵深差在 $[\delta/2,.4)$ 的格位，空缺时所留权至少 $\delta/2$，其余按近配距离计，附加 $h$ 由 $M$ 计。得第二式。

另一方面 $\phi_j$ 只在 $u>\delta$ 非零，在 $u\ge1/4$ 时至少 $.24$。用 LocalFlux (2)，并要求 $50\lambda\le\delta/2$，有
$$
        \sum_j D_j(\phi_j)
           \ge .24 D-C\lambda L_{\delta/2}-C M .                  \tag{4}
$$
局部 Lipschitz 项只有 $\delta-50\lambda\le r(x_p)-j\le1+50\lambda$ 时可能非零。故用到的格位都计在 $L_{\delta/2}$ 内，重数有界。每个改变的三角形在显式 $h$ 项中的重数至多 $C(1+(r(x_z)-y_z)_+)$，$z$ 为重心。这些重心局部有界多个，均可计在 $\mathcal U$ 中的邻近格位上。

## 2. 被选点的真实离格量

还有不使用局部通量的几何界
$$
                         E\le C(L_{.4}+M+T).                      \tag{5}
$$
对 $P\in A$ 取最近整数 $k=\lfloor r(x_P)+1/2\rfloor$。令 $v=r(x_P)-k$。若 $y_P\ge k$，则 $T$ 中此点的项至少 $(y_P-k)/2$。对 $v\le0$ 直接成立，对 $0\le v\le1/2$ 用插值在第一段的斜率 $-v$ 即得。

若 $y_P<k-.05$，与 [FreeLayers §2](FreeLayers.md) 同理，在第 $k-1$ 排或以下有距 $P$ 至多 $.97$ 的格位。其深度差 $r(x_p)-y_p\ge .5-\lambda\ge .4$。若有近点则就是 $P$，否则按空缺收费。$y_P\ge k+.01$ 时直接用刚才的 $T$ 项和覆盖半径。余下的 $P$，用第 $k-1$ 排横向两侧格位，若有近点则横向与第 $k$ 排相应中点的误差至多
$$
            C((y_P-k)_++E_{p_-}+E_{p_+}+h).
$$
确实两端的横距由分离各至少 $.5$ 减上述误差，取较近端又有 $(k-y_P)_+\le C(E_{p_-}+E_{p_+}+h)$。缺位则按常数计。两端的读数差都至少 $.4$。每个扣费格位只涉及有界多个 $A$ 点，$h\#A\le C M$。得 (5)。

由 FreeLayers (1) 和 (3) 的第二式，
$$
 L_{.4}\le C\big(D+M+\lambda(L_{.4}+E+2U/\delta)\big).
$$
联立 (5)。只需 $\lambda\le c_1\delta$ 即可吸收，得到
$$
              E+L_{.4}\le C_2(D+M+T+U),                           \tag{6}
$$
其中 $C_2$ 与 $\delta$ 无关。再代入 (2)–(4)。先选 $\delta$ 足够小，再取 $\lambda/\delta$ 充分小，就得
$$
             \boxed{\qquad \mathcal V(r)\ge
                   c(E+L_{.4}+D+U+T)-C M .\qquad}                 \tag{7}
$$
这比 (1) 多控制了空缺和内部的形变。常数次序之所以可行，是因为在 (4) 中只用 $u\ge1/4$ 部分取得 $D$，没有用最小权 $\delta$ 作这个系数。

## 3. 任意小的二维扰动

给物理平面上的 Lipschitz 函数 $V$，要求
$$
                       \operatorname{Lip}(V+y)\le\epsilon
$$
为充分小的绝对常数。此处 $y$ 是按排高计的坐标函数。$V$ 可含任意常数。每条竖线上恰有一个零点，所得 $r(x)$ 满足 $\lambda\le\epsilon/(1-\alpha\epsilon)$。用这个 $r$ 定义 $M$。则有
$$
 \boxed{\quad \sum_{p\in B} V(p)_+-\sum_{P\in A}V(P)
                         \ge c E-C M .\quad}                     \tag{8}
$$
这里无须 $V$ 凸、可微或分段光滑，也无须先知 $V$ 在什么高度过零。

**证明。** 写 $\eta=V-(r(x)-y)$，则 $\operatorname{Lip}\eta=O(\epsilon)$，$\eta$ 在图上为零。$V$ 和 $r(x)-y$ 同号。$A$ 中在图以上的点，扰动绝对和至多 $C\epsilon T$。余下只要估计函数
$$
                   g=\eta{\bf1}_{y\le r(x)}
$$
在 $\Lambda$ 和 $Y_0$ 两图上的和之差。它是 $C\epsilon$ Lipschitz，且 $|g|\le C\epsilon(r(x)-y)_+$。

先沿深度作一次分解。取 $\omega$ 从 $8$ 至 $9$ 由零线性增至一，两头保持常值。令 $q(z)=\omega(r(x_z)-y_z)g(z)$，则 $g-q$ 和 $q$ 的 Lipschitz 常数均为 $O(\epsilon)$。$g-q$ 只涉及读数差 $0$ 至 $9$。直接在两图间配对，近配者的误差至多 $C\epsilon E$，未配实际点至多 $C\epsilon E$。空缺格位中，读数差至少 $.4$ 的由 $C\epsilon L_{.4}$ 支付，更小的用 $\min(u,\delta)\ge \delta u$（$0\le u<.4$）由 $C\epsilon U/\delta$ 支付。

对 $q$，先把 $Y_0$ 扩至 $Y$。由 FreeLayers (3)，代价至多 $C\epsilon D$。比较 $Y$ 和 $\Lambda$ 时对**每个三角形**扣同样密度的面积积分。在三角形内角为 $\gamma_P$ 时，用
$$
        B_q(T)=\sum_{P\in T}\frac{\gamma_P}{2\pi}\,q(P)
                            -\frac1\alpha\int_T q(z)\,dz .         \tag{9}
$$
绕点角度和为 $2\pi$，两图在扰动外相同，因此所求的和之差恰为 (9) 的差。在公共边界内积分精确相消。

* 若该项可能非零，三角形重心的读数差 $d=r(x_z)-y_z$ 大于 $5$。以顶点之一的值为常数项，三角形面积与 $\alpha/2$ 之差至多 $C e_T$，其余按 Lipschitz 性计，故 $|B_q(T)|\le C\epsilon(1+d e_T)$。所有 $d e_T$ 的和由 $C D$ 控制，和 FreeLayers (3) 同一计数在 $d>5$ 仍有效。
* 距离参考格很近的三角形按三顶点对应比较，**只把常数项的面积误差按 $d e_T$ 计**。准确地，(9) 对常数在理想三角形上为零。在两边都减去同一实际顶点的读数，余下函数局部大小和 Lipschitz 常数均为 $O(\epsilon)$。角度、面积及仿射参数化的变化均至多为 $C$ 倍的三顶点配距和，因此两余项之差至多 $C\epsilon$ 乘配距和。
* 实行此配对时，可先对每个三端均有近点的理想三角形取对应实际面。三条边长小于 $1.1$，确为实际面，且互不重复。未配的有贡献的理想面有一个空缺格位，读数差至少 $.4$。未配的有贡献的实际面也必在这样一个空缺附近。具体地，取面上一点使读数差超过八。若其四个物理单位内每个格位都有近点，则这些格面连续映到对应实际面，完全覆盖该点的小邻域。覆盖可由位移小于 $.001$ 的分片仿射映射及边界度数，也可从内层各完整邻星推出。取点在面内即可。四单位内所有格点的读数差均大于 $.4$。故未配面的常数个数项由 $C L_{.4}$ 控制，重数有界。

于是 $q$ 上的误差合计至多 $C\epsilon(D+L_{.4}+E)$。固定 (7) 中的 $\delta$ 后再缩小 $\epsilon$，全部误差由 (7) 吸收，得 (8)。$\square$

直接把二维扰动沿 $j$ 差分再用 LocalFlux (2) 可能多出一个深度倍数。(9) 利用内部面积分布解除了这个限制，下一步可对全体 Lipschitz 测试函数作对偶。

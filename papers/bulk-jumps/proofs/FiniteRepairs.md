# 同一间距下可恢复点数的有限替换

在小正孔处，[EdgeDecay §2](../../paths/EdgeDecay.md) 给了最优者的单点插入检验和有界长宽下的补点办法。这里要处理几百排甚至更多的区域、任意非最优的拼接产物，以及小到 $o(1)$ 的归一化分差。要防止在急降窗中把间距改小再补点。以下所有操作都在受方原来的方形和原来的分离约束下完成。

## 1. 一次有限替换

固定 [WeightedSurface 定理 1](../../paths/WeightedSurface.md) 范围内的一个正孔面积紧带。用物理方形 $\ell Q$、单位分离，$Q$ 为单位方形，$a=\alpha n/\ell^2,\ \alpha=\sqrt3/2$。记 $K_a,V_a,\tau_a$ 为连续孔、势和临界势值。定义
$$
  L(p)=V_a(p/\ell)-\tau_a,\qquad
  U_Y(p)=\frac1n\sum_{y\in Y}|p-y|/\ell,\qquad
  S_\ell(Y)=\frac1\ell\sum_{i<j}|y_i-y_j| .
$$
这里 $Y$ 是任意 $n$ 点可行构型。用 [OuterResonance](../../paths/OuterResonance.md) 的参照值 $\mathcal B_n(\ell)$，置
$$
       h=\frac{F_n(1/\ell)-S_\ell(Y)}n,\qquad
       d=1+\left(\frac{\mathcal B_n(\ell)-S_\ell(Y)}n\right)_+ .
$$
有 $0\le h\le d+C$。若 $F_n(1/\ell)\ge\mathcal B_n(\ell)-C_0n$ 则 $d\le 1+C_0+h$。例如 [AllClean (1)](AllClean.md) 同一窗口内首单位的全部间距都满足这一条件。

**定理 1**　存在常数 $c_0,C>0$。删去 $A\subset Y$，加入 $B\subset\ell Q$，要求新点互相、与保留点全部满足分离，且与保留点不重合。不先要求两数相等。若 $r=\#A+\#B\le c_0\ell^2$，则
$$
 \boxed{\quad
  \sum_{p\in B}L(p)-\sum_{p\in A}L(p)
                 \le h+C\left(\frac{r\sqrt d}\ell+\frac{r^2}{\ell^2}\right).
 \quad}                                                            \tag{1}
$$
更精确地，左方减去右方误差项（不含 $h$），是一次**实际恢复到 $n$ 点**所能增加的得分除以 $n$ 的下界。可指定不再删新加入的点。$A=B=\varnothing$ 时无需操作。

### 经验势

不限制 $d$ 的增长率。以 $\nu$ 表示单位坐标经验概率与连续最优密度的差。保留 [OuterResonance §1](../../paths/OuterResonance.md) 的恒等式中的非正项，并用带权表面上界，得
$$
     n(-\mathcal E(\nu))+\sum_{p\in Y}(-L(p))_+\le C d .
                                                                    \tag{2}
$$
按 [BoundaryStress (8)](../../paths/BoundaryStress.md) 对负型核用 Cauchy，$U_Y-V_a(\cdot/\ell)$ 的振幅至多 $C\sqrt d/\ell$。其对连续密度的均值是 $\int V_a\,d\nu$。恒等式、(2) 及 $|\mathcal B_n(\ell)-n^2\mathcal E(\rho_a)/2|\le C n\ell$ 给出均值绝对值至多 $C(\ell+d)/n$。$d=O(\ell^2)$，故
$$
               \|U_Y-V_a(\cdot/\ell)\|_\infty\le C\sqrt d/\ell .
                                                                    \tag{3}
$$
在 $\ell\partial K_a$ 的固定比例管内，$|L|$ 与到该曲线的物理距离除以 $\ell$ 可比，在管外 $|L|$ 有正下界。下文用物理有向距离 $z$，孔外为正。

### 点数恢复

置 $T=K(\sqrt d+r/\ell)$，$K$ 取足够大固定常数。先设 $T\le c_1\ell$，$c_1$ 足够小使正负 $2T$ 都在管中。两种补偿都只需 $|L|\le CT/\ell$ 的位置。

* 加入多于删除时，原构型 $z>T$ 的点至多 $n-cT\ell$ 个。取 [FreeEdge §2](../../paths/FreeEdge.md) 的截断 Voronoi 胞，半径 $1/\sqrt3$，每胞面积至少 $\alpha$，允许出墙。可用面积至多 $a\ell^2-c'T\ell+O(\ell)$，因正侧深度 $T-1$ 的管段被排除，外墙仅多出定厚。取 $K$ 大即得。由 (2)，$z<-T$ 的点至多 $C d\ell/T$ 个。故 $|z|\le T$ 还有至少 $2r$ 个原点，扣掉 $A$ 后足够删去所需数量。
* 删除多于加入时，在 $-2T\le z\le -T$ 排至少 $cT\ell$ 个彼此距离三以上的备选点，可取极大三分离网。距任一备选点不足一的原点都在 $z<-T+1$，共至多 $C d\ell/T$ 个，每个至多挡一个备选点。新加入的 $B$ 也至多挡 $r$ 个。取 $K$ 大，余下的足够补齐。

若 $T>c_1\ell$，取 $c_0$ 足够小则 $\sqrt d\ge c_2\ell$，容许 $O(r)$ 次任意位置的改点。多加时直接删原点。少加时仍能不动新点地补回，理由如下。记 $b_0=\min(1-a)>0$，以固定大边长 $H$ 的不交半开正方形铺满 $\ell Q$，只留外沿不足 $H$ 的余条。至少固定正比例的块内有至多 $(1-b_0/2)H^2/\alpha$ 个原点，否则总数超过 $n$，这里先定 $H$ 再令 $\ell$ 足够大。每块留一单位边缘后能放至少 $(H-2)^2/\alpha$ 个三角格点，按平移平均，取 $H$ 使此数比上一界至少多一。使 $c_0$ 再小些，避开含 $A$ 或 $B$ 中点的块后仍有至少 $r$ 块。每需补一个点，拿一块清空后按刚才方法比原点数多放一个，与块外及其他所选块的分离均满足。只动 $O_H(r)$ 个点，全部额外费用为 $O(r)=O(r\sqrt d/\ell)$。

### 真实得分

记补偿后的点计数测度减去原测度为 $\Delta$，质量零，总变差至多 $C r$。精确地
$$
    \frac{S_\ell(Y_{\rm new})-S_\ell(Y)}n
      =\int(U_Y-\tau_a)\,d\Delta+
                  \frac1{2n}\iint\frac{|p-q|}\ell\,d\Delta(p)d\Delta(q).
                                                                    \tag{4}
$$
二次项非正，绝对值至多 $C r^2/n$。以 (3) 换势，加上补偿的 $C rT/\ell$，得到所述下界及 (1)。这里比较闭约束最优值，未对右迹上等号接触的拼接作断言。$\square$

## 2. 两种误差一起付费

设 $Y$ 中指定 $r_-$ 个点在 $z\le-D$，在 $z\ge D$ 另有 $r_+$ 个能同时插入 $Y$ 的点。取 $1\le D=o(\ell)$，$r=r_-+r_+>0$。若 $F_n(1/\ell)\ge\mathcal B_n(\ell)-C_0 n$，则
$$
        h\ \ge\ c\,rD/\ell
                    - C\left(r/\ell+r^2/\ell^2\right).           \tag{5}
$$
事实上同时删除和插入，(1) 左端至少为 $c'rD/\ell$。用 $r\sqrt{h}/\ell\le \varepsilon h+C_\varepsilon r^2/\ell^2$ 吸收。$r>c_0\ell^2$ 时扩大常数即可。特别当 $D\to\infty,\ r=o(\ell D)$ 时，有
$$
                h\ \ge\ c''rD/\ell .                              \tag{6}
$$
无须 $rD/\ell$ 有正下界。在 $h=O(rD/\ell)$ 时，(1) 中两项误差都是 $o(rD/\ell)$，在 (6) 中可保留实际 $\sum|L|$ 的首项。对原最优者 $h=0$，(5) 在 $r=1$ 也给出常数厚度的排空及覆盖，和 EdgeDecay 一致。

## 3. 局部有限位移的另一种检验

若已找到同一点数的可行者 $Y'$，任选一一配对，$\Delta_i=y_i'-y_i$，令 $v_i=\sum_{j\ne i}(y_i-y_j)/|y_i-y_j|$。凸性给
$$
    \ell\,(S_\ell(Y')-S_\ell(Y))\ge\sum_i v_i\cdot\Delta_i .       \tag{7}
$$
若 $Y$ 是全局最优者，右端非正。若右端为零，则每个相对位移后的向量均为原来的同向正倍。若原构型有三个不共线点，这强迫 $y_i'=a_0 y_i+b_0$，$a_0>0$，由三角形闭合及向任意另一个点连线得到。分数相等又给 $a_0=1$。特别只要保留一个固定配对未动点，非平凡有限替换连等号都不能有。此处配对可以在可行性验证后为检验得分另选。(7) 不能作得分变化上界，(4) 中的二次项则给上界。这两个方向在拼接时应分开。

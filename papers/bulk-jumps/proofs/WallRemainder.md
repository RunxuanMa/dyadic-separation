# 水平墙反力去掉最短链后的分布

这里只计竖墙上沿水平方向的反力。先给任意接触图一个区间界，再用空孔阻断穿墙路径。经过这两步，若在孔半高附近仍有与 $mB_y$ 同阶的反力，必须集中在恰好 $m$ 步的链上。没有将余流当成另一份二维平衡。

## 1. 只用真实单位步

沿用 [IntegerPaths §1](IntegerPaths.md) 的有限构型，$\ell=m-\sigma,\ m\ge2,\ 0\le\sigma\le1/10$，$Y=B_y+F$，反力和接触力均非负。高度 $y$ 是 $[0,\ell]$ 中的物理坐标。右墙反力测度记为 $\beta$，从中减去每条最短链在右端的最小水平流量 $r_P$，得到非负余量 $\beta^\rho$。左墙同样成立。若 $I$ 是任意闭区间，$|I|$ 为其物理长度，则
$$
 \boxed{\quad
 \beta^\rho(I)\le F+
       \left(\frac{|I|}{2(1+\sigma)}
                  +\sqrt{\frac{2\ell}{1+\sigma}}\right)Y .
 \quad}                                                           \tag{1}
$$
因而用 $y/\ell$ 作高度，除以 $\ell Y$ 的余量测度在 $Y>0$ 时的每个弱极限都有密度，密度至多 $1/2$。此处不要求有三角格、完整性或重载单边估计。

**证明。** 将真实接触按正水平投影从左向右定向，记边方向 $(a_e,b_e)$，只在 $a_e>0$ 上分解流量 $l_e a_e$。先抽走每个 $r_P$。以体力为端点的路径到右墙的总质量至多 $F$；剩下到右墙的路径从左墙出发，至少 $m+1$ 步，故每条的费用满足
$$
     \sum b_e^2/a_e=\sum(1-a_e)(1+1/a_e)\ge 2(1+\sigma).
$$
允许把边切成几段，按长度比例分摊费用。在任一高度区间 $J$ 内计这些费用的流量积分，至多为
$$
      \sum_e l_e b_e^2\,|\{s\in[0,1]:y_e+s b_e\in J\}|
       =\int_J\sum_{\text{过截线}} l_e|b_e|\,dy\le |J|Y .          \tag{2}
$$
右边取全部实际边，每条边可任取一致的起点和方向，$y_e$ 为其起点高度。用实际竖截力界 IntegerPaths (4)，顶点的有限个高度无关。

令 $L=\sqrt{2\ell(1+\sigma)}$，把 $I$ 向两端各扩 $L$ 得 $J$。对终点在 $I$ 的剩余贯穿路，若不离开 $J$，上述全部费用被计入。否则从最后一次进入 $J$ 到终点的竖向位移模至少 $L$，水平位移至多 $\ell$。按分段的 $a_e$ 加权用 Cauchy，所计费用也至少 $L^2/\ell=2(1+\sigma)$。代入 (2) 得 (1)。对相对开区间用其闭包再取弱极限下界即得密度界。$\square$

## 2. 空弦

若一条内部竖线 $x=x_0$ 在 $a<y<b$ 上与全部实际接触边及站点不交，则对 $h>0$
$$
 \beta([a+h,b-h])\ \le\ F+2\ell Y/h,\qquad
               \beta^\rho([a,b])\ \le\ F+O(\sqrt\ell\,Y).        \tag{3}
$$
首项不去最短链。区间倒置按空集计。只要求这条弦为空，任一侧可以有缺陷。

**证明。** 用到墙的**全部**横流，若 $\Phi$ 是在空弦两端及以外为零的分段线性函数，从经过 $x_0$ 到终点，$\Phi$ 的变化就是它在终点的值。对每条贯穿路径只在该段上应用 Cauchy，水平总长至多 $\ell$。把 (2) 乘上 $|\Phi'|^2$ 的权后相加，得到
$$
       \int\Phi^2\,d\beta\le F\|\Phi\|_\infty^2+
                               \ell Y\int|\Phi'(y)|^2\,dy .        \tag{4}
$$
这里以体力为端点的路只用第一项。置
$$
  d(y)=\min(y-a,b-y)\quad(a\le y\le b),\qquad
     \Phi(y)=\min(h,d(y))_+
$$
并在区间外置零。非空情形在所求区间高度为 $h$，导数模一的总长度是 $2h$，得 (3) 首式。选 $h=\sqrt\ell$，用 (1) 计两端，用 (3) 首式计中间，或直接在同一分解中只计一次体力源汇，即得余量的断言。$\square$

## 3. 固定正孔的后果

回到两种开窗。取 [AllTips (1)](AllTips.md) 或 [SeventhTips (1)](SeventhTips.md) 的有界亏损全局最优者，$w=(y/\ell-1/2)/\sqrt3$，$D$ 为当前孔的半高。由 [ChainBlocks §2](ChainBlocks.md) 末段的排孔和中轴内切圆，可取 $x_0=\ell/2$，在上下孔尖各去掉常数物理长度后竖弦为空，常数留出一整步。因此
$$
 \begin{aligned}
    \beta^\rho\{|w|\le D+\epsilon\}
       &\le \left(\frac{\sqrt3\,\epsilon\ell}{1+\sigma}
                                      +O(\sqrt\ell)\right) Y,\\
    \beta\{|w|\le D-\epsilon\}&\le F+O(Y/\epsilon)
                                                \quad(\ell\epsilon\gg1).
 \end{aligned}                                                    \tag{5}
$$
首行 $\epsilon\ge0$，用 (1) 另付两端。$F\le Y$。任何最短链端点有 $|w|\ge D-O(1/m)$，因为沿链竖幅至多 $\sqrt{2m\sigma}$，在中线处也要避开空弦。此时 $Y>0,\ X=O(mY)$ 的序列上，用 $\ell Y$ 归一，任意弱极限在 $|w|<D_{\lim}$ 无质量，在 $|w|=D_{\lim}$ 的质量全部来自最短链。

特别在 $B_y=1,\ M=O(m^{-.111}),\ F=o(1)$，$mg\to G\in(0,\infty)$ 下，若 $Eg\,\beta$ 在某个孔尖高度有原子，则有一族最短链 $\mathcal P_0$ 一致趋于该高度，在固定中央截断以外仍须有
$$
     \liminf \sum_{P\in\mathcal P_0}
       \frac{r_P}{g}\sum_{\substack{e\in P\\|\xi_e|>a_*}}
                          \frac{b_e^2}{a_e}>0                      \tag{6}
$$
（沿取到该弱极限的序列）。这里取 AllTips 或 SeventhTips 所给的充分小固定截断。取逐渐缩小的窗口对角化，得 $g\sum r_P$ 正下界；每链有 $\sum b_e^2/a_e\ge2\sigma$，而截断内 $r_P/a_e\le l_e$，全部费用由相应的孔尖估计除以 $g$ 后为 $o(1)$。

**反向检验。** (5) 去掉中央断排高度的同阶墙力，与整个断排翼的实际横向弯曲功为零是不同的结论。(6) 把剩余原子定位到链的两翼。固定 $G$ 时可先令 $\epsilon\downarrow0$ 去掉高度余量；不能用 $\epsilon G=o(1)$ 约束另一批不同网格。即使整个原子消失，远侧完整带仍可以有与 $mB_y$ 同阶的墙力。

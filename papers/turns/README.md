# Paper VII · 正方形内最大距离和的平方根奇异性

[English PDF](paperVII.pdf) · [中文 PDF](paperVII-zh.pdf) · [English TeX](paperVII.tex) · [中文 TeX](paperVII-zh.tex) · [Shared source · 共用正文](paperVII-body.tex)

**For every fixed positive integer $r$, each sufficiently large $n$ has at least $r$ distinct inverse integers $1/m$ at which the global maximum is continuous with a square-root loss on the right.** Thus $V(n)\to\infty$ and $K(n)\to\infty$ through all integers. Here $V$ counts continuous turns with right derivative $-\infty$, $K$ counts all continuous downward turns and $J$ counts genuine jumps. [Paper V](../jumps/paperV.pdf) defines the counts. [Paper VI](../paths/paperVI.pdf) gives a lower bound for $J$ along an explicit subsequence.

**任给正整数 $r$，每个充分大的 $n$ 至少有 $r$ 个不同的内部间距 $1/m$，全局最优值在这些点连续，右侧损失具有平方根首项。** 这里 $V$ 计右导数为负无穷的连续下折，$K$ 计全部连续下折，$J$ 计真跳跃。故 $V(n)$ 与 $K(n)$ 均沿全部整数趋于无穷。[论文 V](../jumps/paperV-zh.pdf) 定义各项计数，[论文 VI](../paths/paperVI-zh.pdf) 给出显式子列上的真跳跃次数下界。

## Three scales · 三个尺度

Write $\alpha=\sqrt3/2$, $g=m-\alpha k$, $a_m=\alpha n/m^2$ and $t_m(E)=(m-Eg^2/2)^{-1}$. The integers satisfy $0<c_0\le mg\le C_0$ with fixed bounds and $a_m$ lies in a fixed closed interval sufficiently close to one, strictly below one. The required lower threshold on $m$ may depend on this interval and both bounds.

| Result · 结论 | Quantifiers · 量词 |
|:--|:--|
| Theorem 1.1 · 全体整数 | Choose $r$ first. Select $r$ different widths using shifted continued-fraction grids. The resulting jump-free intervals are disjoint and have lengths comparable to $n^{-2}$. 先固定 $r$，再令 $n$ 充分大。没有指定 $V(n)$ 的增长速度。 |
| Theorem 1.2 · 固定点数与小窗口 | At fixed $n,m$, the loss at $1/m+h$ is $A_{n,m}\sqrt h+o_{n,m}(\sqrt h)$ with $A_{n,m}\asymp n^2$. Every optimizer at the center has depth one. Throughout $0<\sigma\le\lambda g^2$, $h=\sigma/[m(m-\sigma)]$, the loss is between two constant multiples of $n^2\sqrt h$. 固定点数的等价式与整个无跳小窗内的一致上下界分开陈述。 |
| Theorem 6.1 · 第一段压缩 | On $0\le E\le1$ the loss divided by $nmg$ is $C(a_m)\sqrt E+o(1)$ uniformly. The sum of jump sizes on this closed interval is $o(n)$. 第一段的连续下降承担首阶损失。真跳点的参数若有聚点，只能是 $1/4$（同侧前沿）或 $1$（对侧前沿）。这两个数是必要条件，是否发生真跳待定。 |

For $m^2-3q^2=1$, choose $k=2q$. Then $mg\to1/2$, so all populations in the indicated band share the turn $1/m$. This Pell example illustrates a common separation. The all-integer count uses a separate arithmetic argument.

取 $m^2-3q^2=1$、$k=2q$ 时，$mg\to1/2$，同一面积带中的所有整数点数共用折点 $1/m$。对于任意充分大的点数，用移位连分数网寻找多个不同的折点。

## Proof map · 证明依赖

The numbered sections of the two PDFs use the same formulas and theorem labels. The linked Chinese technical supplements supply the detailed estimates. Read the claims in the following order.

| Manuscript | Detailed proofs | Main step · 关键步骤 |
|:--|:--|:--|
| §§1–2 | [Inputs](proofs/Inputs.md) · [RegisteredEdge](proofs/RegisteredEdge.md) · [BulkComparison](proofs/BulkComparison.md) · [NoBubbles](proofs/NoBubbles.md) | Retain the old free edge, restore the exact population, control the signed energy error, and obtain local uniform displacement limits. 保留原自由边并控制换点的二次能量。 |
| §3 | [SlitWork](proofs/SlitWork.md) · [ContinuousTurns](proofs/ContinuousTurns.md) | Bound vertical reactions using only local stress control near the hole. A separate secant argument already forces continuous turns, without the pinning lemma. 用局部应力排除真跳，割线比较独立给出 $K(n)\to\infty$。 |
| §4 | [PinnedStrip](proofs/PinnedStrip.md) · [ForcedStrip](proofs/ForcedStrip.md) | Propagate a one-sided bound up from either bottom parity. Iterate through and below the scale $m\sqrt\sigma=m^{-4}$. 处理短底排的例外列，证明精确贴墙和任意小压缩下的压力下界。 |
| §5 | [NearWork](proofs/NearWork.md) · [UniformOpening](proofs/UniformOpening.md) · [RootTurns](proofs/RootTurns.md) | Pay for near contacts, avoid cancellation of the crossing step and open all straight chains. The cone calculation also gives the coefficient directly. 控制近接触间隙，统一打开直排，并给出首项系数的有限维公式。 |
| §6 | [FrontCost](proofs/FrontCost.md) · [FrontStress](proofs/FrontStress.md) | Use full rows to control interrupted rows, then isolate every possible jump before summing the losses. 先确定两条前沿，再用两翼剩余高度限制全部跳点的位置。 |

The principal earlier inputs are [Paper II](../polytopes/SeparationPolytopes.pdf) on one-sided expansions and rigid cores, [Paper IV](../surface/paperIV.pdf) on matching, the [weighted packing comparison](../paths/WeightedSurface.md), [band estimates](../paths/BandWork.md), [boundary stress](../paths/BoundaryStress.md), [free edge](../paths/FreeEdge.md), [row variation](../paths/RowBending.md) and [second bend](../paths/SecondBend.md). Paper VII uses earlier geometric lemmas. Neither the parameter-39 jump theorem nor its score-cover certificate is needed.

## Proof audit · 证明审查

The source reviewed was [research/bulk-jumps at a72f171](https://github.com/RunxuanMa/dyadic-separation/tree/a72f1719ad0a5eb2c8a609b9d5aa4c859b542de6/papers/bulk-jumps). The pre-integration main revision was [8562d11](https://github.com/RunxuanMa/dyadic-separation/tree/8562d11448492760e7fe55665f0fcaac132f181e). The 20 pre-existing file targets linked from these proof notes agreed byte for byte at the two revisions. The local [input note](proofs/Inputs.md) states the exact dependencies used here. Later compression intervals, deletion of adjacent sites and the unfinished side-block argument are outside the paper.

**Short bottom row.** A step in the original pinning proof inferred a lower bound at every site of the first long row from the existence of one good successor for each site of the bottom row. The implication fails even in the two-row velocity cone. With $s=\sqrt3$, give the short row velocity $(1,0)$ and the long row horizontal velocity zero. Set $sv=-1$ at its left endpoint and $sv=1$ elsewhere. All horizontal, diagonal and wall inequalities hold to first order. This example concerns the inference between rows.

**短底排修复。** 原论证由每个短排点存在一个好后继，推到上方长排每个点都有好前驱。上面的两排速度给出了反例。修订后的 [PinnedStrip §§2–3](proofs/PinnedStrip.md) 用式 (6a) 证明至多有一列例外，两次跨长排后每个点至少有两个不同前驱。前两层的额外代价用短底排水平位移总量控制，再沿固定多个长排传播正项吸收。第 5 节处理极大位移出现在短底排的情形。[ForcedStrip](proofs/ForcedStrip.md) 和 [RootTurns](proofs/RootTurns.md) 分别保留了有误差和一阶零误差的版本。

The repaired proof allows one exceptional column at the first long row. Two long-row transitions suffice to give every site two distinct ancestors. The first two levels are paid for by propagating the positive contributions of the bottom row through a fixed number of levels. The same correction is used in the pressure recurrence and the tangent-cone estimate.

**Other points checked.** The signed-width extension in [Inputs §1](proofs/Inputs.md) covers $\ell>m$ without using a positive-compression estimate there. [FrontCost §3](proofs/FrontCost.md) uses a quantile with $|\{v>c\}|\le 1-2r\le|\{v\ge c\}|$, preserving possible ties. The working assumptions of [SlitWork](proofs/SlitWork.md) are local near the hole. The proof of the cumulative jump estimate uses [FrontStress](proofs/FrontStress.md) as well as the value profile.

另核对了左窗的宽度符号、分位数取值遇到平台时的不等式、孔尖局部归一化以及从单跳估计到累计跳幅所需的排除步骤。上述审查针对本文采用的证明与列明的既有输入。本文未作 Lean 形式化。副分支的其余研究不在此次整理范围内。

## Replay · 复算

From the repository root use Python 3.10 or later with assertions enabled, a C++17 compiler and TeX Live with XeLaTeX, Latin Modern, Noto Serif CJK SC, Noto Sans CJK SC and TikZ. Run the following in Bash. The two Python tests use the standard library.

```bash
set -e
python3 -I papers/turns/certificates/audit.py
python3 -I papers/turns/certificates/opening.py

# Earlier geometric comparisons used in the proof
python3 -I scripts/weighted_flux/second_bend.py
out="$(mktemp -d)"
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all \
    scripts/weighted_flux/check.cpp -o "$out/weighted"
"$out/weighted" scripts/weighted_flux/{wall,diag,mixed}.txt
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all \
    scripts/check_wall_flux.cpp -o "$out/walls"
"$out/walls"

# Build the two PDFs in an isolated output directory
(
  cd papers/turns
  for stem in paperVII paperVII-zh; do
    for pass in 1 2 3; do
      xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
          -output-directory="$out" "$stem.tex"
    done
  done
)
printf 'PDF directory %s\n' "$out"
```

| Check | Observed result · 复算结果 |
|:--|:--|
| [audit.py](certificates/audit.py) | 97,625 bottom-row patterns at widths 3–7, every predecessor set through width 256, 80 Pell solutions, 2,100 shifted blocks and rational checks on the front and spacing scales. |
| [opening.py](certificates/opening.py) | 8,192 staircase patterns, both parities. The selected-chain remainder is strictly below $-1/640000000000000000$ with the explicit test tolerances. |
| [Second bend](../../scripts/weighted_flux/second_bend.py) | 2,101,820,856 diagonal steps verified by integer runs on two grids of both parities, 6,909 wall boxes and 121 ramp intervals. |
| [Weighted flux](../../scripts/weighted_flux/check.cpp) | 28,694 wall, 409,989 diagonal and 310,737 mixed triangle boxes, plus 5,774 angular rectangles. |
| [Wall flux](../../scripts/check_wall_flux.cpp) | 22,368 and 47,120 triangle boxes in the two comparisons, at depths 24 and 28. |

These runs check finite inequalities and regression examples. The compactness arguments, general quantifiers, equilibrium identities and asymptotic assertions are analytic. The tests give no numerical threshold for “sufficiently large”. This manuscript has no Lean verification.

上述复算覆盖有限不等式及回归用例。紧性、一般量词、平衡恒等式与渐近结论由解析论证给出。程序没有给出“充分大”的数值门槛。

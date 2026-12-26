# Shifted grids in fixed cubes

The Lean entry point is [Jammed.LayersWide](lean/Jammed/LayersWide.lean). These results concern limits along increasing sequences of populations. The independent-vacancy argument gives separate [all-population bands](check/Vacancy.md).

## Construction

Use $t$ horizontal and $s$ vertical axes, both positive, with $d=t+s$. Choose a set $E_b\subseteq\{1,\ldots,t\}$ of size $w\ge1$ for each vertical coordinate $b$. Require that these sets cover the horizontal axes. Write $T(S)$ for their symmetric difference over $b\in S$. A sufficient condition for every nonempty subset $S$ of the vertical axes is

$$
 w|S|+3|T(S)|\ge4w
 \quad\text{or}\quad
 w\le2\ \text{and}\ |S|\ge2.
$$

For positive integers $m,k$ and $0<\delta<1/2$, $h>1/2$, $w\delta^2+h^2=1$, $m+\delta=kh$, use the points

$$
  \left(I_a+\delta\left(\sum_{b:\ a\in E_b}J_b\bmod 2\right)\right)_{a=1}^{t}
  \ ,\qquad (hJ_b)_{b=1}^s,
$$

where $I\in\{0,\ldots,m\}^t$, $J\in\{0,\ldots,k\}^s$. The centres have minimum separation one in $[0,m+\delta]^d$. In the physical unit cube the radius is $r=1/[2(m+\delta+1)]$.

For two points in different vertical layers let $S$ record the differing vertical parities. If $S$ is empty, some vertical difference has magnitude at least $2h$. Otherwise the squared distance is at least $|S|h^2+|T(S)|\delta^2$. For the first alternative, multiply its inequality by $\delta^2$ and use $3h^2-w\delta^2=4h^2-1>0$ to obtain

$$
 3(|S|h^2+|T(S)|\delta^2)
 \ge 4w\delta^2+|S|(3h^2-w\delta^2)\ge3.
$$

The second alternative works since $h^2=1-w\delta^2>1/2$ for $w\le2$. In one layer use the integer horizontal grid. For $w\ge3$ the unweighted condition $|S|+|T(S)|\ge w+1$ implies the first alternative.

Along each horizontal unit chain the corresponding velocity component is nondecreasing. It is nonnegative when the chain starts on the lower wall and nonpositive when it ends on the upper wall. On each vertical step with the same horizontal index, the horizontal scalar products in the contact inequality are all nonpositive. The velocity component in the step direction is therefore nondecreasing along that chain. Its ends lie on opposite walls so this component vanishes throughout. Every horizontal contribution then vanishes separately. At each endpoint every toggled component vanishes because the two velocities have opposite weak signs. Coverage fixes every component everywhere.

## Ratios and endpoints

Take $Q=2/\sqrt3$ for $w=1$, $Q=\sqrt2$ for $w=2$ and $Q=2$ for $w\ge3$. For any $1\le q\le Q$ use

$$
 m\ge64t,\qquad k=\max(m+1,\lfloor qm\rfloor-8t).
$$

Thus $m<k\le Qm$. The strictly increasing function $w x^2+((m+x)/k)^2$ starts below one at zero and exceeds one at $1/2$, since $(4-w)k^2\le4m^2$. The unique root at level one gives the required shift and $h=(m+\delta)/k>1/2$. The population $n=(m+1)^t(k+1)^s$ increases strictly with $m$. The density estimate, uniform in the full ratio interval, is

$$
 \left|n\omega_d r^d-\omega_d q^s/2^d\right|
 \le \omega_d d(8t+3)\,r .
$$

Indeed $(m+1)r$ and $(k+1)r$ are in $[0,1]$ and differ from $1/2,q/2$ respectively by at most $(8t+3)r$. Telescope the product of the $d$ factors.

The fixed lag $8t$ gives strict room even at endpoint ratios. Use $m'=m-1$ and $k'=\lfloor Q(m-1)\rfloor$. Here $8/7\le Q\le2$ gives $k'-k\ge5t$. Bernoulli's inequality gives

$$
 \left(\frac m{m+1}\right)^t(k'+1)
 \ge \left(1-\frac{t}{m+1}\right)(k'+1)
 \ge k'+1-2t\ge k+1.
$$

Consequently $m^t(k'+1)^s\ge n$. The new centre box is smaller. Restricting the new grid to $n$ sites gives a larger physical radius.

## Examples

* A single vertical axis and all $t$ horizontal coordinates yield the planar interval $[\pi/4,\pi/(2\sqrt3)]$ for $t=1$, a multiplier of $\sqrt2$ for $t=2$ and a multiplier of two for $t\ge3$. The one-axis planar arrangement is the staggered family of Gensane. The planar velocity argument was already used in the repository's `Separation/JumpStaggerRigid.lean`.
* With $t=w=2$ and the same pair in every vertical direction the multiplier ranges from one to $2^{s/2}$.
* Any covering family of distinct triples works with $Q=2$. For one selected triple the symmetric difference has size three. For two, it is nonempty and even. For three, it is odd. Four or more selections require no check. This gives the multiplier interval $[1,2^s]$. With $t=s=4$, take the four complements of singletons. In dimension eight the resulting interval is $[\omega_8/256,\omega_8/16]$.

## A polynomial denominator relative to the volume of the unit ball

In this paragraph $k$ counts groups of three positions in a word. For integers $k\ge1$ and $6\le s\le6^k$, use $t=18k$ horizontal axes arranged in $3k$ blocks of six. Give each vertical axis a word of length $3k$ over six symbols and select the indicated member of each block. Thus $w=3k$. Include the six constant words to cover every horizontal axis. Require every pair of words to agree in at most $2k$ positions.

Such words exist by a greedy count. For a fixed word $x$, weight every possible word $y$ by $10^{a(x,y)}$, where $a(x,y)$ counts agreements. The sum is $15^{3k}$, by multiplication over the positions. At most

$$
  15^{3k}/10^{2k}\le 36^k
$$

words agree with $x$ in more than $2k$ positions. As long as fewer than $6^k$ words have been chosen their excluded sets cover fewer than $6^{3k}$ words. This argument starts with the constant words and includes the selected words in their own excluded sets.

Two different masks have symmetric difference of size at least $2k$. An odd number of masks toggles at least one axis in each block. For $|S|\ge4$ the vertical term alone suffices. These bounds verify the weighted condition. With $Q=2$, the interval in dimension $d=18k+s$ extends from $\omega_d/2^d$ to $\omega_d/2^{18k}$.

In particular, for every $d\ge60$ take $k=\lceil\log_6 d\rceil$ and $s=d-18k$. Then $s\le6^k$ and $s\ge6$. For the latter inequality use $18k+6\le60$ when $k\le3$ and $18k+6\le6^{k-1}<d$ when $k\ge4$. Since $2^{18}\le6^7$ and $6^k\le6d$, the closed interval

$$
 \left[\frac{\omega_d}{2^d},\frac{\omega_d}{(6d)^7}\right]
$$

is included. The polynomial occurs in the denominator relative to $\omega_d$, which also depends on $d$. This estimate concerns fully jammed packings in the fixed cube and gives no optimality assertion.

## Lean scope

All modules are under `lean/Jammed/` and use the namespace `Jammed.Layers`. The development uses finite sums of squared coordinate differences and includes a relabelling to `Fin n → Fin d → ℝ`. The dimension-dependent unit ball volume is a nonnegative real parameter. The identification of that parameter with a Euclidean volume and external density upper bounds are analytic inputs.

| Module | Main declarations and scope |
|---|---|
| `LayersCode` | Covering condition, parity argument, one-axis, repeated pair, arbitrary distinct covering triples, the four complementary triples |
| `LayersBasic` | Grid coordinates, size, parity switches, one-step coordinate identities |
| `LayersPacking` | `grid_packing` proves every wall and pair inequality |
| `LayersRigidity` | `grid_rigid` proves that every feasible velocity is zero |
| `LayersShape` | Existence for every integer choice above by the intermediate value theorem, ratio caps and floor bounds |
| `LayersUnit` | `unit_grid` implements relabelling and the actual unit-cube walls and radius |
| `LayersRoom` | `grid_interior` proves existence of a strict competitor at the same population |
| `LayersDensity` | `density_error` gives the displayed quantitative error for a general nonnegative lag |
| `LayersLimit` | `grid_limit`, `cover_interval`, `all_dimensions`, `single_high`, `pair_interval`, `triples_interval`, `eight_interval` prove the sequence, convergence and interval statements |
| `Layers` | `disks` substitutes π. `Spectrum.realise` uses the generic fixed-box isolation theorem to derive actual local uniqueness in the unit cube |
| `LayersPhysical` | `Spectrum.strict` gives [strict local maxima](General.md) at the physical radii |
| `LayersWords`, `LayersMask` | `words` proves the six-symbol greedy estimate and `word_cover` verifies the weighted condition |
| `LayersWide` | `word_interval`, `wide_interval`, `polynomial_interval` give the general and large-dimension conclusions |

The parameter theorem proves existence of the fitted shift, which suffices for the construction. The scalar uniqueness observation above is not used as a formal premise.

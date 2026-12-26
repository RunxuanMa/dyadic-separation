# A uniform multiplicity bound on a linear mesh

[Population.md](Population.md) gives the checkerboard rate as a function of the mean optional occupancy. Use natural logarithms and write $L=\sqrt2(2+\sqrt3)$, $\kappa=\pi/(4L^2)$, $P_0(z)=1+40z^4+93z^5+38z^6+2z^7$ and

$$
x(\phi)=\frac{2\phi/\kappa-39}{3},\qquad
s(\phi)=\frac{\log 2+3h(x(\phi))}{39+3x(\phi)},\qquad
h(x)=\inf_{z>0}\bigl(\log P_0(z)-x\log z\bigr).
$$

**Theorem.** Let $I=[a,b]$ with $39\kappa/2<a<b<30\kappa$ and $c<\min_I s$. There are $d,C>0$ such that for every sufficiently large integer $n$ a single finite set $D_n$ of positive interior radii satisfies

$$
|D_n|\ge dn,\qquad
\{n\pi\rho^2:\rho\in D_n\}\subset I,\qquad
\sup_{\phi\in I}\min_{\rho\in D_n}|n\pi\rho^2-\phi|\le C/n.
$$

Each $\rho\in D_n$ supports at least $\exp(cn)$ inequivalent fully jammed packings after removing labels and square symmetries. Every such packing is isolated at fixed radius and is a strict local maximum of the radius. A larger feasible radius exists for that same $n$.

## Proof

Put $\alpha=2-\sqrt3$, $u=\sqrt{\kappa/b}$ and $v=\sqrt{\kappa/a}$. For the array with parameters $(m,p)$ use

$$
t=\frac{m+\alpha p+1/L}{\sqrt n},\qquad
\rho=\frac1{2(L(m+\alpha p)+1)},\qquad n\pi\rho^2=\kappa/t^2.
$$

With $F,H$ as in [Population.md](Population.md), put $E=16mp+2p^2+2p$ and $k=n-(16m^2+4m+7F+E)$. Under the population and room conditions of [`Refinement.Enough`](lean/Jammed/RefinementAllocation.lean) the geometric construction gives a multiplicity of at least

$$
M(n,m,p)=\frac{2^F}{8}[z^k]P_0(z)^H.
$$

Consider any sequence satisfying those conditions with $n\to\infty$, $p/\sqrt n\to0$ and $t\to t_0\in[u,v]$. Then $m/\sqrt n\to t_0$, $E/n\to0$, $F/n\to t_0^2/2$, $H/n\to3t_0^2/2$ and $k/H\to x(\kappa/t_0^2)\in(0,7)$. The [exact coefficient theorem](lean/Jammed/PopulationRate.lean) gives eventual positivity and

$$
\frac{\log M}{n}\longrightarrow
\frac{t_0^2}{2}\bigl(\log 2+3h(x(\kappa/t_0^2))\bigr)
=s(\kappa/t_0^2)>c.
$$

Consequently some fixed $\delta>0$ ensures $M\ge\exp(cn)$ for **all** sufficiently large $n$ and all eligible $(m,p)$ with $t\in[u,v]$ and $p\le\delta\sqrt n$. Otherwise choose failures with $n_j\ge j$ and $p_j/\sqrt{n_j}\le1/j$ for each $j\ge1$. Compactness gives a subsequence with $t_j\to t_0\in[u,v]$, contradicting the strict inequality above.

Take $g=1/\sqrt{30}$ and $\varepsilon=\min\{\delta,g,(u-g)/2,(2-39v^2)/72\}>0$. The [Pell grid](lean/Jammed/RefinementNet.lean) with $p\le\varepsilon\sqrt n$ satisfies the population and room conditions for large $n$. It supplies at least $(v-u)\varepsilon n/16$ distinct radii and covers $[u,v]$ to within $12/(\varepsilon n)$. The map $t\mapsto\kappa/t^2$ is Lipschitz there with constant $2\kappa v/u^4$. Thus one may take $d=(v-u)\varepsilon/16$ and $C=24\kappa v/(\varepsilon u^4)$. The compactness argument leaves $\delta$ existential.

## Optimized base

The maximum $s_*$ of this checkerboard rate occurs at an interior density and $\lambda=\exp(s_*)$ satisfies $\lambda^{39}=2P_0(1/\lambda)^3$. For every $c<s_*$ continuity gives a nondegenerate compact interval containing that density in its interior with $\min_I s>c$. Since $1.35199237<\lambda<1.35199238$, the choice $c=\log(1.35199237)$ yields at least $(1.35199237)^n$ inequivalent packings at **each** radius of a linear mesh for every sufficiently large $n$. The interval and mesh constants may depend on $c$. This bounds the total number of jammed packings from below. The maximum and the rate formula refer to the specified checkerboard family.

## Lean verification

All entries are in `Jammed.Plane.Uniform`.

| File | Main declarations |
| --- | --- |
| [UniformBase](lean/Jammed/UniformBase.lean) | `continuous_value`, `minimum_attained`, `minimum_pos` |
| [UniformScale](lean/Jammed/UniformScale.lean) | `Scaling`, `Scaling.side_limit`, `Scaling.strips` |
| [UniformRatios](lean/Jammed/UniformRatios.lean) | `Scaling.compulsory`, `Scaling.optional`, `Scaling.weights` |
| [UniformLimit](lean/Jammed/UniformLimit.lean) | `Scaling.limit`, `Scaling.exponential` |
| [UniformControl](lean/Jammed/UniformControl.lean) | `control` |
| [UniformBand](lean/Jammed/UniformBand.lean) | `rich`, `Mesh`, `band` |
| [Uniform](lean/Jammed/Uniform.lean) | `neighborhood`, `optimized`, `explicit_multiplicity` |

The geometric input is discharged by [Expanded.realized](lean/Jammed/Expanded.lean) and [Required.inventory](lean/Jammed/ExpandedGraft.lean). The final statements have no geometric hypothesis.

The seven files compile under Lean 4.24.0 with `-DwarningAsError=true`. Direct `#print axioms` checks on `band`, `optimized` and `explicit_multiplicity` return exactly `propext`, `Classical.choice` and `Quot.sound`.

An independent [kernel replay](check/Replay.lean) of the 161 project modules in the dependency closure of `Jammed.Uniform` checked 3,458 logical constants, including 2,625 theorem declarations. Three repeated equation lemmas had identical types and proof terms. The axiom union was again `propext`, `Classical.choice` and `Quot.sound`. This check used a separate build directory and precompiled external dependencies.

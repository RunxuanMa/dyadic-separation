# The Number and Density Spectrum of Jammed Equal-Disk Packings in a Square

**Runxuan Ma** · **paperIII** · Revised draft · [中文导读](README-zh.md) · [First draft archive](https://github.com/RunxuanMa/dyadic-separation/tree/f175dffaf162cacb98ca041145f76b69e67605af/papers/jamming)

**正方形内等圆卡塞堆积的数量与密度谱**

[English PDF](paperIII.pdf) · [中文 PDF](paperIII-zh.pdf) · [English LaTeX](paperIII.tex) · [中文 LaTeX](paperIII-zh.tex) · [Figures](figures/) · [References](refs/)

The paper proves a linear lower bound for the number of interior radii at each sufficiently large population and an inverse-linear mesh in compact subintervals of the open density band. The [verification guide](VERIFICATION.md) identifies the formal entry points for each result, separate mathematical arguments and exact checks.

### Counting results

Write $B(n)$ for the total count across radii with disk labels and square symmetries removed. The [manuscript](paperIII.pdf) proves, for all sufficiently large $n$,

$$
(1.35381830)^n < B(n) = O(n^{-2}\lambda^n),\qquad \lambda=18.87811086\ldots .
$$

For at least a linear number of distinct interior radii, the multiplicity at that one radius already exceeds $(1.35381830)^n$. With or without movable disks the **number of positive local maximum values** is $O(n^{-5/2}(9+4\sqrt5)^n)$. Neither planar estimate is used to infer a finite number of weakly maximizing configurations.

The [contribution guide](refs/Contributions.md) and [verification record](VERIFICATION.md) distinguish these mathematical estimates from the formal results. In particular [Totals](lean/Jammed/Totals.lean) proves exponential growth of the total quotient count with a lower bound of $cn(1.35199237)^n$. The larger base in the manuscript comes from a replacement argument and a row recurrence. The resulting entropy limit is proved for **all jammed fillings of the unextended frame**. The existence of a limit for the unrestricted count remains open.

### Building the manuscripts

Run the following from this directory with Python 3.10+ and Tectonic. The Chinese source uses Noto Serif CJK SC and Noto Sans CJK SC. Alternatively put static Noto SC instances of weights 400 and 700 alongside the source as `Serif400.ttf`, `Serif700.ttf`, `Sans400.ttf` and `Sans700.ttf`. The six bilingual TikZ drawings are generated from the construction and shared by both versions.

```sh
python3 -I -B figures/draw.py --check
python3 -I -B check/manuscripts.py
tectonic -X compile --untrusted paperIII.tex
tectonic -X compile --untrusted paperIII-zh.tex
```

[manuscripts.py](check/manuscripts.py) compares labels, displayed mathematics, environments, citation frequencies and figure sources. Use `python3 check/manuscripts.py --pdf` with PyMuPDF to check the distributed PDFs for embedded fonts, unresolved text, page links and metadata. The [manuscript workflow](../../.github/workflows/jamming-manuscripts.yml) rebuilds both editions using XeLaTeX and BibTeX. Font versions can affect line and page breaks.

### Conventions

In the unit square we call a packing fully jammed if the tuple of **all** its centres is isolated at the given radius. A lower bound on full jamming counts strict local maxima of the clearance function. The upper bound for weak local maximum values allows movable disks. These conventions answer the fixed-container questions raised by [Hinow, §4](https://arxiv.org/pdf/1209.4053#page=7). The walls never deform.

## Formal results

Set $L=\sqrt2(2+\sqrt3)$. The following statements concern physical configurations, including the disk-to-wall margins.

* [Linear.lean](lean/Jammed/Linear.lean), theorem `Jammed.Plane.Expanded.band`, gives at least $cn$ distinct interior radii at every sufficiently large $n$ for any nondegenerate compact interval in $(39\pi/(8L^2),30\pi/(4L^2))$. The fractions form a $C/n$-net there and each radius has at least $\exp(cn)$ inequivalent fully jammed packings. The [angular rigidity argument](Angular.md) and [construction of the square cut](lean/Jammed/Expanded.lean) discharge the geometric assumption of the arithmetic mesh.
* [Spectrum.lean](lean/Jammed/Spectrum.lean), theorem `Jammed.Plane.band`, gives, for every compact interval of positive length in the **closed** band
  $[39\pi/(8L^2),30\pi/(4L^2)]$, at least $c\sqrt n$ distinct interior fully jammed radii at **every** sufficiently large $n$. Their fractions lie in the interval and cover it within $C/\sqrt n$. At each radius at least $\exp(cn)$ configurations remain after removal of labels and square symmetries. `all_sizes` includes the two endpoint limits.
* [Joined.lean](lean/Jammed/Joined.lean), theorem `Jammed.Plane.joined`, extends the closed interval up to $\pi/(2\sqrt3)$ along population subsequences. [Layers.lean](lean/Jammed/Layers.lean) and [LayersLimit.lean](lean/Jammed/LayersLimit.lean) give the corresponding fixed-cube constructions.
* [GeneralCounting.lean](lean/Jammed/GeneralCounting.lean) bounds the total number of unordered fully jammed packings with at most $n$ balls by $C_d^n$ in every fixed dimension. It also bounds the number of weak local maximum **values**. [GeneralGraph.lean](lean/Jammed/GeneralGraph.lean) develops the geometric restrictions on the contact graph with wall vertices.

The original 27-site construction and the reduced checkerboard are both covered by [Construction.lean](lean/Jammed/Construction.lean). The latter can leave half the interior tile centres open. The unscaled computations use a squared diameter of eight. [Strict.lean](lean/Jammed/Strict.lean) returns to physical coordinates, proves strict local maximality and supplies a competitor at a strictly larger radius with the same population.

### Further geometric and arithmetic results

* [Population and symmetry](Population.md) gives the allocation formulas, explicit constants and proof interfaces. The fixed-rim classification in [Alphabet](lean/Jammed/Alphabet.lean) starts with arbitrary real coordinates. The exact 174 fillings have population polynomial $Z(z)=1+40z^4+93z^5+38z^6+2z^7$. [AlphabetArray](lean/Jammed/AlphabetArray.lean) realizes all independent choices and proves the coefficient lower bound in the unit square. [Refinement](lean/Jammed/Refinement.lean) separates the two-parameter mesh from the geometric construction. [AlphabetOptimal](lean/Jammed/AlphabetOptimal.lean) proves a lower bound of $1.35199237^n$ at one interior radius for every sufficiently large $n$.
* [Uniform rates](Uniform.md) proves the explicit bound at linearly many radii. [Independent movable disks](Movable.md) proves that the same radius can have fully jammed realizations and weak maxima with a positive fraction of disks in independently variable positions.
* [Rigidity and upper bounds](General.md) details the weak-maximum reduction, contact-list comparison and fixed-dimensional encoding.
* [Staggered arrays](Layers.md) and [independent vacancies](check/Vacancy.md) describe two distinct quantifiers for density intervals in higher dimensions. The first uses a sequence of populations. The second attains limits along all large populations and proves exponential growth of the total number for each fixed $d\ge3$.

The originality and literature audits cover [fixed walls, rigid subpackings and enumeration](refs/Fixed.md) and [periodicity, density and entropy](refs/Periodic.md). They distinguish previous results from adaptations and from the new simultaneous estimates.

## Reproduction

From a clean checkout at the repository root, use Python 3.10 or later, the pinned Lean 4.24.0 and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. On first use fetch the external dependencies. No build of either companion paper is required.

```bash
python3 -I -B papers/jamming/check/verify.py
python3 -I -B papers/jamming/check/extended.py
lake update
lake exe cache get
lake env python3 -I papers/jamming/check/rebuild.py --jobs 2
```

[The exact checker](check/verify.py) reconstructs the geometry in $\mathbb Z[\sqrt3]$ and checks [the stress and motion data](check/cell.json), proximity, port identities, two independent wheel orientations and the local alphabet. The modular rank test gives a lower bound on real rank and the three rigid motions and a certified additional field give the matching upper bound. [The second checker](check/extended.py) reconstructs face incidences, positive stress and rank for nine arrays, including two different prescriptions at the same width. The finite tests complement the arbitrary-size arguments.

[The clean builder](check/rebuild.py) topologically sorts every source under [lean/Jammed](lean/Jammed), uses a new temporary directory, rejects proof shortcuts and compiles with warnings as errors. [The replay tool](check/Replay.lean) starts from the external dependencies alone and checks the project against a cumulative kernel environment. The allowed dependency closure is contained in `propext`, `Classical.choice` and `Quot.sound`. The formalization uses the real numbers of Mathlib. No numerical optimization result is assumed.

The refined planar upper estimates use separate rooted-map arguments and external enumeration. The sparse-frame rank estimate and the optimality of the planar, three-dimensional and eight-dimensional packing densities are also outside the formalization.

The research direction and the four- and seven-site filling prescription were supplied by Runxuan Ma. OpenAI Codex assisted with mathematical development, literature analysis, implementation and verification.

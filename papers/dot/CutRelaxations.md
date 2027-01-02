# Two limitations of projection-based relaxations at genuine jumps

**Status:** rigorous conditional comparison with the established six-point solutions; negative result for two proposed upper-bound methods. No new jump, no new bound on J(n), and no contradiction to the repository's theorems. Independently explored with AI assistance (Dot); 2 January 2027. Baseline: [c832b5d](https://github.com/RunxuanMa/dyadic-separation/tree/c832b5d85923d4fb1f81e7f35125186ffb9b3976). The exact optimal configurations at the two critical values are taken from [the six-point supplement](../square/supplement/six.md). The conditional negative type identity is already used in [J120-small-spacing §3](../square/J120-small-spacing-zh.md); the integerized projection bound is already used in the six-point supplement §2.2.

## 1. The ordinary measure relaxation

For a configuration of n points let μ be its counting measure (mass n), and define E(μ)=½∫∫|x−y|dμ(x)dμ(y). For every signed measure σ of zero total mass, writing Dθ(s)=σ({x:eθ·x≤s}), the projection formula gives E(σ)=−½∫₀^π∫ Dθ(s)² ds dθ. This follows from |x−y|=½∫₀^π|eθ·(x−y)|dθ and the one-dimensional identity for zero-total-mass signed measures. Hence E is concave on measures of fixed mass. This fact alone cannot justify a sharp maximum on the convex hull of strictly feasible counting measures.

At the first genuine six-point jump, d=(√7−1)/3, the supplement identifies the closed-side winner as the four corners and (½,h),(½,1−h), where h=(1−d)/2. Its score is
`4+2√2+5d+4√(1/4+(1−h)²)`.

Take Y to be the following rational six-point configuration:

    (0,0), (550/1000,0), (1,317/1000),
    (1,1), (0,1), (500/1000,770/1000).

Let R be quarter-turn rotation about the square center. Both Y and RY have minimum separation exactly 0.55>d, verified by rational squared distances. Their average counting measure ν=(μ_Y+μ_RY)/2 belongs to the convex hull of strictly feasible counting measures. The exact arithmetic checker establishes

    E(ν) > 13.37120623,
    F_6(d) < 13.25813961,
    E(ν) − F_6(d) > 0.11306662.

The actual jump is only about 0.08345. Thus any upper bound that must majorize the energy on this full convexification cannot certify this jump. This is not a failure of the conditional negative type inequality itself, nor does it rule out methods incorporating stronger integer constraints or a suitable symmetry quotient.

## 2. Integerizing the symmetrized projection bound is not sufficient in general

For a half-plane H_{θ,s}={x:eθ·x≤s}, write K_g(H) for the number of sites in H after applying a square symmetry g∈D4. Let z=8⁻¹ Σ_g K_g(H) and

    g₆(z)=z(6−z),     f₆(z)=g₆(z)−{z}(1−{z}).

Here f₆ is the concave linear interpolation of g₆ at the integers. The fourfold rotational and reflection symmetry of the objective and Jensen's inequality imply
`S(Y) ≤ B(Y) := ½ ∫₀^π ∫ f₆(z(H_{θ,s})) ds dθ`.
This is precisely the type of integer correction used successfully in the first regime of the six-point supplement. However, it does not by itself give the needed upper bound on the strict side of every jump.

At the second genuine six-point jump e=2−√2, take Y with coordinates in units of 10⁻⁹:

    (0,0), (0,1000000000), (585787438,1000000000),
    (1000000000,585784023), (998000000,0), (366919471,456636652).

All sites lie in the unit square and the exact minimum squared distance is 343146914928482193/10¹⁸ > e². Thus Y is a strict competitor at e. Its D4-averaged counting measure has 36 distinct support sites. The checker proves

    12.94636051777831 < B(Y) < 12.94636051777833,
    F_6(e) < 12.94457898350564,
    B(Y) − F_6(e) > 0.00178153427.

For the F₆(e) comparison, the supplement's exact P5 formula is used at e: the points (0,0),(e,0),(1,1−e),(1,1),(1−e,1),(0,e). Their distances are enclosed by rational interval arithmetic. Consequently even the integerized D4 projection bound exceeds the closed-side global winner at a strict competitor. A uniform bound of this form cannot certify the jump on its own.

### Exact integration and replay

For the finite symmetrized support, take the perpendicular direction of each pairwise difference, normalized to a primitive integer ray in the upper half-plane; add the two horizontal boundary rays. Sort by the sign of the cross product. Between the resulting 245 distinct rays the projection order is fixed. With ordered support points pᵢ and cumulative counting mass cᵢ, the integral over s is exactly the scalar product of eθ with Σᵢ f₆(cᵢ)(pᵢ₊₁−pᵢ). Integrating between directions a and b replaces eθ by (sin b−sin a, cos a−cos b). Every endpoint sine and cosine is an integer coordinate divided by the square root of an integer. The checker sums outward rational bounds on these finitely many quantities; all verification assertions use integer and rational calculations. Floating-point conversions are used only for printing.

Run from the directory containing this file:

```sh
python3 verify_cut_relaxations.py
```

No external packages are required. Do not run Python with optimization flags that disable assertions.

## 3. What the bound discards

The exact discarded nonnegative correction at each cut is

    f₆(z)−E[g₆(K)] = Var(K)−{z}(1−{z})
                    = E[(K−floor(z))(K−floor(z)−1)],

where K is the count under a uniformly chosen square symmetry. Any count outside the two adjacent integers contributes at least two to the last product. Thus elementary integerization captures only the minimum possible variance at a given mean, not the actual distribution of counts across the orbit. An improved approach would need a geometrically certified additional count-dispersion or other integrality bound, uniformly over strictly feasible competitors. These examples do not establish or disprove the all-integer divergence of J(n), and do not prove any limitation of a method retaining the full joint count constraints.

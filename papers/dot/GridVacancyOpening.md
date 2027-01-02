# Stress-rich square grids with a vacancy: a quantitative opening

**Status:** elementary geometric theorem for explicit configurations, not a statement about global optimizers. Independent research note, 2 January 2027 (UTC+8), with AI assistance (Dot). Baseline: [c832b5d](https://github.com/RunxuanMa/dyadic-separation/tree/c832b5d85923d4fb1f81e7f35125186ffb9b3976).

The qualitative fact that a proper subset of a complete square lattice cannot itself contain a rigid core also follows from [MixedRows](../square/MixedRows.md) and the core/opening criterion of Paper II. The purpose here is to give an explicit uniform finite opening and to compute its sharp local coefficient for a single vacancy, together with an obstruction to inferring finite rigidity from the fraction of contacts carrying force.

## 1. Statement

Put t=1/m for an integer m≥1 and let G be the complete grid {(i/m,j/m): 0≤i,j≤m}. Remove one arbitrary grid site (a/m,b/m), leaving X. For any labeled configuration Z write δ(Z) for the minimum pair distance. Define O_X(r)=max{δ(Z)−t: Z lies in the square and max_i |Z_i−X_i|≤r}, using Euclidean displacement at each site.

**Theorem.**
1. For any proper subset of G with at least two sites, one can strictly increase minimum separation beyond t while moving every site by at most r, for every 0<r≤3/(32m). The increase above t is at least r²/144, uniformly in m.
2. For X=G with exactly the one prescribed vacancy, the exact coefficient is
   - lim_{r↓0} O_X(r)/r² = 1 if the vacancy is strictly interior;
   - lim_{r↓0} O_X(r)/r² = 1/2 if the vacancy is on a wall (including a corner).
3. Nevertheless there is a balanced nonnegative unit self-stress on 2m² contacts, with equal horizontal and vertical total stress. The fraction of contacts in its support tends to one, and m² of the m²+2m sites have zero velocity in **every** feasible first-order velocity field. Thus near-complete support, isotropy and a fraction of pinned sites tending to one do not by themselves force a rigid core.

Result 3 is distinct from saying a large-pressure *optimal* packing has no rigid core. We do not prove optimality of these grids, nor are these configurations close to triangular saturation (their bulk density parameter tends to √3/2). In particular this is not a counterexample to the conjecture J(n)→∞.

## 2. Explicit finite opening (uniform in m)

Use temporarily the enlarged square [0,m]², where original separation is one. Let 0<ε≤1/32, d=ε²/(16m), and for an index i and vacancy coordinate c define

    U_c(i) = ε(1+i/m)             if i<c,
             0                    if i=c,
             −ε(1+(m−i)/m)         if i>c;

    V_c(i) = d i                  if i<c,
             0                    if i=c,
             −d(m−i)              if i>c.

Move (i,j)∈X by the vector
    ( U_a(i) if j=b, otherwise V_a(i),
      U_b(j) if i=a, otherwise V_b(j) ).

The coordinates remain within the square: the shifts point into the side containing the missing coordinate and have magnitude at most 2ε. Each site moves by at most 3ε in Euclidean norm.

Check horizontal contacts (vertical contacts are the transposed case).
* In row b the surviving contacts have both indices on the same side of a. Their horizontal length increases by ε/m.
* In a full row j≠b, contacts not incident to column a have horizontal length 1+d.
* A contact incident to column a has horizontal length at least 1−md and vertical difference at least ε−md. Hence its squared length is at least
  (1−md)²+(ε−md)² ≥ 1−ε²/8+(15ε/16)² ≥ (1+d)²,
  because ε≤1/32 and m≥1.

Noncontacts start at distance at least √2; their length after the change is ≥√2−6ε>1+d (squaring the positive comparison 1+6ε+d<√2 suffices). Therefore all sites are separated by at least 1+d. Rescale by m and set ε=mr/3. The displacement is at most r and the achieved increment in the original square is d/m=r²/144. A proper subset of G misses at least one site, and is contained in the corresponding one-vacancy configuration. Restrict the construction to its sites, proving assertion 1.

## 3. Sharp small-ball coefficient

Continue in original unit-square units. Fix m and vacancy coordinates, with r→0. Define c_a as 1 if 0<a<m and 1/2 otherwise, and similarly c_b; put c=min(c_a,c_b).

### Upper bound

In every full horizontal row, the first-order horizontal velocities are nondecreasing along its unit contacts and cannot point out through a wall. Consequently they are all zero. The same argument on complete columns pins vertical velocities there. For any sequence of configurations Z with δ(Z)≥t and displacements bounded by r→0, any subsequential limit of (Z−X)/r satisfies these first-order inequalities (expand the squared contact length and the wall constraints).

Take a complete horizontal row j≠b. Its m original horizontal contacts have new horizontal difference t+ξ_e>0 for small r, and vertical difference η_e. Their lengths are at most t+ξ_e+η_e²/[2(t+ξ_e)] by the square-root inequality. Since the new two row endpoints remain in the square, Σ_e ξ_e≤0. Writing D=δ(Z)−t, summing over the row gives

    m D ≤ Σ_e η_e²/[2(t+ξ_e)].

For edges not touching column a, both endpoints belong to full columns, so η_e/r→0 on every convergent normalized-displacement subsequence. For edges touching column a, |lim η_e/r|≤1 since the other endpoint is pinned vertically and each displacement has Euclidean norm at most r. There are 2c_a such edges. Since mt=1, division by r² gives limsup D/r²≤c_a. The same argument on a full column gives ≤c_b. Compactness of the normalized displacements justifies taking a subsequence realizing any limsup, including a priori unbounded ones. Applying this to maximizing Z proves limsup O_X(r)/r²≤c.

### Lower bound

We construct a perturbation X+h v+h² w, with h→0, all vectors in original Euclidean units. Set v_x(i,j)=+1 to the left of the vacancy in row b and −1 to the right in row b, zero on other rows. Set v_y similarly to +1 below the vacancy in column a and −1 above, zero on other columns. Each |v|≤1.

For j≠b define, with N_a(i) the number of edges (k,k+1) incident to a among 0≤k<i,

    w_x(i,j)=c_a i − (m/2) N_a(i).

For j=b define w_x(i,b)=c i if i<a and c(i−m) if i>a. Define w_y by interchange of rows and columns, using c_b for complete columns. The second-order normal displacements vanish at the endpoints of every complete row or column because N_a(m)=2c_a and N_b(m)=2c_b. In the deficient row/column, first-order inward displacement at any occupied wall endpoint allows the prescribed second-order change. All points therefore remain in the square for small h.

At every original horizontal contact, the first-order horizontal difference vanishes. Its length has the expansion

    t+h²[Δw_x+(Δv_y)²/(2t)]+O_m(h³).

In full rows, Δv_y is zero except at edges touching column a where it has absolute value one. By construction the bracket is exactly c_a for every full-row contact, and c for all contacts in row b. Vertical contacts have brackets c_b or c. Other pairs have positive initial separation slack. This gives δ(Z)≥t+c h²−O_m(h³). The displacement is at most h+O_m(h²); choosing h=r−O_m(r²) appropriately gives an admissible configuration in the r-ball with δ(Z)−t≥c r²−O_m(r³). This proves the limit. The O_m constants in this sharp asymptotic need not be uniform; the separate construction of §2 supplies the uniform lower bound.

## 4. Extensive force support without a rigid core

Give weight one to every horizontal contact along each of the m complete rows (all rows except b), and to every vertical contact of the m complete columns (all columns except a); give remaining contacts zero weight. Use a matching unit wall reaction at each end of these complete chains. Each chain balances individually and their superposition is a nonnegative self-stress. Its contact stress sum in either axial direction is m². In particular its normalized contact tensor is exactly the scalar matrix I/2.

The number of original contacts is 2m(m+1) minus the degree of the removed site, that degree being 2, 3 or 4. Therefore the support contains a proportion 2m²/[2m(m+1)−deg]→1. Every site whose indices are different from both a and b lies at the intersection of full rows and columns. By the first-order wall argument its two velocity components are forced to be zero. There are exactly m² such sites; the remaining 2m sites admit the nonzero motion v from §3. Despite those constraints, the explicit openings exclude a rigid core by the criterion of Paper II. In fact any subset of these sites can also be strictly opened, by restriction.

This gives a quantitative example of the distinction between a force network and an actual rigid core, even with almost all contacts carrying stress. Any argument for true jumps using high pressures or almost-complete support needs additional geometric or optimality information. The result does not constrain networks on a near-triangular grid enough to resolve the deep-window problem.

## 5. Replay

Run the accompanying standard-library script with assertions enabled:

    python3 verify_grid_vacancy.py

It checks rational squared-length inequalities for both ε=1/32 and ε=1/100 and verifies the second-order contact and active-wall conditions for all 818 possible vacancy positions on grids m=1,…,12. No floating-point arithmetic is used. This is regression evidence for the explicit formulas; the all-m result follows from §§2–4.

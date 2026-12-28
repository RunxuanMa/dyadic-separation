# Finite profiles at the maximum regular pressure

We prove that the supremum in [ImplementRows](ImplementRows.md) is an **exact finite optimization** for each seed and list of first coordinates. No bound on the number of atoms or rows has to be assumed. A clipping inequality charges every small nonzero tail, even on a column whose two neighbors have very small levels at that time. Uniformity over the pressure tests is essential, since the optimizing test can change during clipping.

## 1. Statement

Use the notation and lists in [OrderedPressure](OrderedPressure.md) and [ImplementRows](ImplementRows.md). For a chain with $m$ columns put
$$
     r_i(j)=\min(u_i(j),1-u_i(j)),\qquad
         M(u)=\sum_{\rm chains}\sum_{i,j} r_i(j) .
$$
Use all chains including reflections, so that the sum of the column counts is $h$. Put $D=D(S,y,u)$. In addition to regular lists, in the first estimates we allow overlapping orbits and rows at endpoints. Require the order (1) of ImplementRows whenever $y_j$ lies in **open** low. Write $C_0(y)=C(y)/(Ge)$ for a test of OrderedPressure (3).

**Theorem 1.** There are effective constants $c>0,C_*<\infty$ depending only on the seed such that for $D\ge0$ and $0<\delta\le1/4$, clipping every entry by the same rule
$$
 u_i^\delta(j)=\min(1,\max(0,(u_i(j)-\delta)/(1-2\delta)))
$$
preserves all required order comparisons and gives
$$
    D(S,y,u^\delta)\ \ge\
              D+c\sum_{\rm chains}\sum_{i,j}\min(\delta,r_i(j))
                    -C_*\delta .                                 \tag{1}
$$
In particular a regular list attaining $D_{\rm reg}(S)$ has at most a fixed number of strictly fractional entries. This also holds for any limiting data of actual competitors as in ImplementRows Theorem 2 with $D=D_{\rm reg}(S)$. The condition on different orbits in that theorem still applies.

**Theorem 2.** One can compute an integer $R_*$ from the seed alone such that $D_{\rm reg}(S)$ is unchanged by requiring every column to have all its mass on $[-R_*,R_*]$ in diagonal steps, allowing changes of partition. It equals the maximum of finitely many polynomial optimization problems on compact sets. The angular variables need only be taken at vertices, using the value from the specified side. In particular $D_{\rm reg}(S)$ is a real algebraic number if the coordinates of $S$ are algebraic, as they are for every list from DigitPrices. This is an existence and finiteness bound, with no efficiency claim for large orders.

## 2. Uniform sampling and a preliminary bound

Use $c_0=Je/2$. There is an integer $L$ such that **every** $L$ successive rows contain a point of open low, and also one with $C_0(y_j)\ge c_0$, for every test. The two points may differ. Indeed one low arc has length at least $le$, and $C_0$ has mean $Je$ and total variation at most $4h(l+1)$. To see the latter, in (3) of OrderedPressure each $U_i$ increases by a total of at most $l+1$ before its final plateau, since its upward slopes are at most one inside a gap of at most that length. Its total decrease is no larger. Sum over the differences in the gaps. One may take a continued fraction denominator $L$ of $z$ with
$$
            8/L<le/2,\qquad 8\cdot4h(l+1)/L<c_0.
$$
In a block of that length the orbit is within $1/L$ of the translated rational grid, giving interval error at most $8/L$ in proportions. Summation by parts gives the assertion for all the indicated tests, without a bound on the number of pieces. Also $0\le C_0\le J$.

In a row set $v_i=u_{i+1}-u_i$ with endpoints $u_0=0,u_{m+1}=1$ and write $P=\sum_i (v_i)^-$. Then
$$
 f=P-\tfrac12\sum_i|v_i|(1-|v_i|),\qquad
              \sum_{i=1}^m r_i\le 2h\sum_i |v_i|(1-|v_i|).
$$
For the second inequality use the triangle inequality for distance to the integers from the initial zero, and $\operatorname{dist}(v,\mathbb Z)\le2|v|(1-|v|)$ on $[-1,1]$. For each adjacent pair, descending intervals in rows $L$ or more apart have disjoint interiors, since at least one low link intervenes. Thus $\sum P\le hL$ over all rows and chains, using the $L$ residue classes separately. When $D\ge0$, every test gives $\sum C_0 f\ge0$, by the exact signed infimum of OrderedPressure. Hence
$$
                      \sum C_0(y_j) r_i(j)\le4h^2JL.
$$
Each column of $r_i$ is unimodal, with variation at most one. In blocks of $L$ use a sample where $C_0\ge c_0$, paying at most $L$ times the variation on each block. It follows that
$$
                   M(u)\le M_0=4h^2JL^2/c_0+hL.                    \tag{2}
$$

## 3. Proof of the clipping estimate

Call a level early when $u_i<1/2$ and late otherwise. In one row put $t_i=\min(\delta,r_i)$ and
$$
         P_1=\sum_{\rm early} t_i u_{i+1}
                           +\sum_{\rm late} t_i(1-u_{i-1}).
$$
Clipping is a nondecreasing function and commutes with complementation. The row satisfies
$$
                  f(u^\delta)-f(u)\ge P_1-10\delta\sum_i r_i .    \tag{3}
$$
Indeed $f$ is convex with derivative $2u_i-u_{i-1}-u_{i+1}$ in the $i$-th coordinate. At early entries $u_i^\delta-u_i=-t_i+O(4\delta r_i)$ with absolute error at most $4\delta r_i$, directly from the formula. Use the opposite sign at late entries. The derivative has absolute value at most two. The terms $-2r_it_i$ cost another $2\delta r_i$ and the remaining neighbor terms omitted in (3) are nonnegative.

Let $H=(h+2)L$. In each chain remove from consideration the indices $j$ within $H$ of a change from early to late in any column. Even charging all entries in these rows, the sum of discarded $t_i(j)$ over all chains is at most $(2H+3)h^2\delta$. For any remaining early entry choose a row $j'$ between $j+hL$ and $j+(h+1)L$ with $C_0(y_{j'})\ge c_0$. Let $i'$ be the end of the consecutive early run starting at $i$ in the direction of larger indices. These statuses are unchanged between $j$ and $j'$. By propagating at low links and using monotonicity at other steps we obtain
$$
                  u_{i'}(j')\ge u_i(j),\qquad
                 u_{i'+1}(j')\ge1/2 .
$$
Thus $C_0(y_{j'})P_1(j')\ge c_0 t_i(j)/2$. At a late entry use the previous rows and reverse and complement the columns. Explicitly at a low link the inequality $1-u_i(j)\ge1-u_{i+1}(j+1)$ permits the backward propagation. The chosen sample is in the analogous backward interval. Each sampled row is charged at most $h(2H+1)$ times. This gives
$$
 \sum C_0 P_1\ge c\left(\sum t_i(j)-(2H+3)h^2\delta\right),
                  \qquad c=\frac{c_0}{2h(2H+1)} .
$$
Now sum (3), apply (2) and take the infimum over the same test class. This proves (1) with $C_*=10JM_0+c(2H+3)h^2$.

For a regular maximizing profile, the left side of (1) is at most $D_{\rm reg}(S)$. For an extracted list satisfying the hypotheses of ImplementRows Theorem 2 the same upper bound holds after clipping. Indeed the finite-grid information used to reimpose the order in that proof was the existence of at most one missed comparison along each run meeting a site. Clipping preserves all the other comparisons, so the same interpolation and small perturbation argument applies. Dividing by $\delta$ and letting $\delta\downarrow0$ proves the bound on the number of strictly fractional entries. $\square$

## 4. A bound on the number of rows

The all-singleton partition with whole atoms gives $D=0$. Thus we may suppose $D\ge0$ on the regular lists used in the supremum. Choose
$$
             A>4M_0+C_*/c+1
$$
integral. If more than $A$ entries are strictly fractional take $\delta$ to be the $(A+1)$st largest $r_i(j)$. This exists by summability and is at most $1/4$ by (2). By (1) the value increases strictly, and at most $A$ fractional entries remain. In all further arguments start with at most $A$ such entries.

Write $b_i=\min\{j:u_i(j)\ge1/2\}$. The only possible nonconstant behavior of each column lies in $[b_i-A-1,b_i+A+1]$. We have
$$
                       b_{i+1}\le b_i+L
$$
by using a low link in the next $L$ steps. The opposite difference is not bounded by this argument. Cut a chain wherever
$$
                b_i-b_{i+1}>B=2A+2hL+10h+10 .                    \tag{4}
$$
Reflect all cuts. The reflected median convention at an exact tie can shift a median by up to $A+1$. Use the cut decision in the first half, with the reflected columns re-indexed from those same lists.

For such a cut the columns to the left have $b_t\ge b_i-hL$ and those to the right have $b_t\le b_{i+1}+hL$. Thus the possible nonzero row ranges on opposite sides are disjoint and more than $8h$ apart. Splitting the chain keeps all row weights in total at the old phase. In fact the row identity for concatenation is
$$
                f(v\mathbin{\|}w)=f(v)+f(w)+v_{\rm last}(1-w_1).
$$
Here the last term is zero in every row by the separation. The same is true on the reflected side by reversal and complementation. New comparisons needed inside each subchain were already required.

Initially give these parts the same orbit. We check that it is possible to make them regular with arbitrarily small pressure loss. The ranges just separated cannot have a common lifted time in two occupied slots. Indeed, within one original chain this equality would give $j-j'=i-i'$ by irrationality, where $i,i'$ are the lifted slots and $j,j'$ the row numbers. Two gaps containing the same time have indices differing by less than $5h$, since they have lengths at most $l+1<4$ and both endpoints decrease by one per turn. Other original orbits were already disjoint. Thus independent small perturbations of the parts, respecting reflections, preserve the order of all relevant row times with the possible exception of ties **within** a part. Such ties persist as well. The low tests required for its finitely many nonconstant comparisons persist by avoidance of endpoints. The cut integral converges as in ImplementRows §4. In making this argument the many intermediate whole rows may have zero weight. They can simply be omitted from the signed integral.

After the cuts each subchain has median range at most $hB$. Translate its row numbering, compensating by the corresponding change of initial angle, and take the reflected numbering on the reflected subchain. With
$$
                       R_*=hB+A+4
$$
all mass offsets are now in $[-R_*,R_*]$. This proves the first assertion of Theorem 2.

## 5. Finite optimization and the direction of approach

There are finitely many partitions and at most $2R_*$ rows per chain to retain. Represent the independent starting phases in a unit interval. Subdivide by their gap memberships, all high and low transitions relevant to the comparisons, and the orders of the times in the common table of OrderedPressure §3. All these tests are affine in the angles and $S$, using boundedly many lifts. For example, write each occupied time as
$$
         \tau=e^{-1}(y+jz-(i+1/2)z+n)
$$
in the specified gap using an integer $n$ in a bounded range. The arguments are made on the relative interiors, keeping compulsory equalities. In each region the column constraints are fixed closed linear inequalities in $[0,1]$, independent of the angles. The two fixed outside rows impose the zero and one boundary values. Only regions approachable by regular phases are used. For fixed $S$ this is a finite check for the open regions, since the other forbidden orbit coincidences are countably many proper affine hyperplanes. A regular point on a subdivision boundary can be approximated from an adjacent region with the same limiting value. Its finitely many rows avoid all endpoints, and equal lifted times of such rows must be from the same chain, hence persist. The argument by integration in ImplementRows §4 applies. Repeated event times for integration alone do not affect the value.

For fixed column entries the pressure is convex on each region by (6)–(7) of OrderedPressure. It has a continuous extension **from that region**, either by the finite dual or by the integral after ordering its finitely many event times. In the latter formula it is a sum of lengths times minima over finitely many cut choices. Each minimum uses quadratic polynomials of the entries and each length is affine on a further subdivision by the order of events. The supremum over angles therefore needs only vertices of the closed regions, with the value extended from the appropriate side. This applies to boundary regions as well by the preceding approximation.

Finally the column polytope is compact and the finitely many expressions are continuous there. A minimum over finite choices can be represented by a variable bounded above by each expression, maximized with its nonnegative length coefficient. The variables can be restricted to a compact interval containing all candidate values. This proves the claim about polynomial optimization. For algebraic $S$, all coefficients and vertices are real algebraic. Elimination over the real closed field of real algebraic numbers shows that the maximum is real algebraic. $\square$

### Near equality

At any regular list with $D\ge0$, (1) implies
$$
            \sum \min(\delta,r_i(j))
                  \le (D_{\rm reg}(S)-D+C_*\delta)/c .           \tag{5}
$$
In particular the sum of **all** $r_i(j)$ after the largest $A$ is at most $(D_{\rm reg}(S)-D)/c$. To see this, if needed take the same $(A+1)$st largest value as in §4. The first $A$ already pay $A\delta$ in the left side of (5). The same estimate holds under the separate-orbit hypothesis of Theorem 1 for extracted profiles. The constants here are uniform over $S$.

The result limits the width of every contributing column at saturation. It does not bound the motion of the column centers through the finite meshes. In particular, the availability of the extremal value from one side of a vertex does not give equality at finite spacing. One must still compare nearly coincident orbits and the next-order score variation.

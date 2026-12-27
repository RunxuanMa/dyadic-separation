# Two countable rotation orbits at bounded score loss

[TwoLimits](TwoLimits.md) gives two limiting coordinates when the loss from the closed optimum is $o(1/k)$. Here we allow an **arbitrary fixed multiple** of $1/k$. The possible limiting coordinates are then confined to two countable rotation orbits. At finite resolution there is a polynomial bound in the logarithm of the resolution. The proof controls the placements of all competing packings in this range, including the whole interval of loss in [ExtraRows](ExtraRows.md).

## 1. Results

Fix an even ordinary primitive level of [EvenReturns (1)](EvenReturns.md), with its notation $s=\sqrt3$, $h=2r$, $b,q,p,c,z,e,M,k,N,T,Z,\ell,B,t^0$. In particular $z=(p+e)/h$, $e=1/(b+sh)$, $N=2Mk$, $Z=T+1$ and $T/N=z+O(N^{-2})$. Use
$$
           d=2-s,\quad \rho=1-2d,\quad w=d^2,\quad R=(s-1)/2 .
$$
All estimates here are for a fixed orbit as $k\to\infty$, with constants allowed to depend also on $C$ in the next display.

**Theorem 1.** Fix any $C<\infty$. Consider packings $Y$ with
$$
                 \delta(Y)\ge t^0,\qquad
                 k[F_n(t^0)-S(Y)]\le C .                        \tag{1}
$$
Use their first-half median indices $m_i$, $0\le i<r$, after symmetry and ordering as in EvenReturns. Choose the coordinates $x_i$ by
$$
              (2m_i+1)/N=(2i+1)z-e x_i\pmod1,\qquad 0<x_i<1.   \tag{2}
$$
As there, bounded adjustments of the medians are allowed. Every limit of any of these coordinates belongs to
$$
 \boxed{\quad \{R+j\rho\bmod1:j\in\mathbb Z\}
              \ \cup\ \{1-R+j\rho\bmod1:j\in\mathbb Z\}.\quad}    \tag{3}
$$
For every $k^{-1/2}\log k\le\epsilon\le 1/2$, a single union of
$$
                    O((1+\log(1/\epsilon))^{C_1})
$$
intervals of length $\epsilon$ suffices for all the $x_i$ at that grid size. In particular the closure of the set of limiting coordinates for a given bound in (1) has upper box dimension zero. The closure is taken at that bound, not after removing it.

**Theorem 2.** The union of possible median indices in (1) has size $O(k(\log k)^{C_2})$ out of $N\asymp k^2$. In any physical box of side $\sqrt k$ in the unfolded integer coordinates $(m\bmod 2M,m\bmod 2k)$ the count is $O(\sqrt k(\log k)^{C_2})$. All these assertions hold for bounded losses from either endpoint of ExtraRows (2) on its class of orbits by increasing $C$.

These results do not imply a jump. In particular (3) constrains one phase, while the phase $Tm/N$ and the physical coordinates also influence the competition.

## 2. A return inequality

For the rotation $D(x)=x+\rho\bmod1$ write
$$
 \begin{aligned}
     F(x)&=w-4x+2{\bf1}_{x>d}+{\bf1}_{x>2d},\\
     H(x)&=a_*x^2+B_*x,\qquad a_*=s/6,\quad B_*=(3+s)/6,\\
     C_j(x)&=\sum_{i=0}^{j-1} F(D^i x)+H(D^j x)-H(x) .
 \end{aligned}                                                     \tag{4}
$$
Use oriented sums for negative $j$ and coordinates in $[0,1)$. A side at a discontinuity means the same side throughout each finite list of tests. Put $S(x)=R+w(x-R)$ and $I=S((0,1))$. The first return of $S(x)$ to $I$ is $S(Dx)$ with the cost $C_1(x)$, by [TwoLimits (4)–(5)](TwoLimits.md) at the fixed coefficients. Its time is 13 for $x<2d$ and 15 for $x>2d$.

We first prove a statement solely about this rotation. For $K>0$ suppose
$$
                        C_j(x)\ge-K\quad(|j|\le N_0).             \tag{5}
$$
Exclude $x\in\mathbb Z+\mathbb Zs$ for the finite statement. The limiting version can also use one-sided limits of finite sequences avoiding those points. For $N_0\ge2$ the solutions can be covered by $O_K((1+\log N_0)^{C(K)})$ intervals of length $1/N_0$. All limits along $N_0\to\infty$ belong to (3).

### Entering the smaller interval

Let $A=R-d$, $B'=R+d=1-R$ and $\epsilon_0=1/1000$. Use the following rule to choose a shift $j$ and pass from $x$ to $x'=S^{-1}D^j x$.

1. On $I$ use zero.
2. Within $\epsilon_0$ of $A$ or $B'$, write $x=t+\xi$ with $t$ the nearer one. If $\xi<0$ use $j=-8,-7$ respectively, so $x'=B'+\xi/w$. If $\xi>0$ use $j=7,8$ respectively, so $x'=A+\xi/w$. At equality use the latter rule. The cost satisfies $C_j(x)\le -27|\xi|$.
3. Elsewhere some $|j|\le13$ has $D^j x\in I$ and $C_j(x)<-1/50$.

All statements in this rule have the following exact replay.

```
python3 -B scripts/peak_paths/phase_codes.py
```

It uses ordered pairs of rationals in $\mathbb Q(s)$ and checks the first-return identity as well. Subdivide at the two special centers and the ends of their neighborhoods, and the pullbacks by $D^i$, $|i|\le13$, of $0,d,2d$ and the endpoints of $I$. On each open interval the shifts entering $I$ are fixed and every cost is affine. Compute its two one-sided endpoint values by interpolation from the trisection points. In rule 2 the slope and translation tests use both endpoints. For rule 3 intersect the half-intervals where each available cost is at least $-1/50$. This leaves the empty set even retaining ties. There are 5 base intervals, 4 special intervals and 56 other intervals with 71 affine tests. The only artificial breaks in this procedure are covered by the special estimates as well. Genuine breaks belong to $\mathbb Z+\mathbb Zs$, since so do the endpoints of $I$. The updates preserve avoidance of that ring.

### Counting the words

After $m$ updates the sum of their costs is the cost of **one** shift of length at most $C_0 w^{-m}$. Indeed every shift at depth $i$ lifts to a shift inside $S^i((0,1))$ by the first-return identity including the inverse shifts. The largest time between successive visits to an interval of length $w^i$ for $D$ is $O(w^{-i})$. Use a continued fraction denominator of $\rho$ between $4w^{-i}$ and $C w^{-i}$, possible by bounded partial quotients. Its orbit block is within one mesh width of a translated uniform grid. Thus the geometric series of lifted lengths gives the bound, and costs add by the cocycle identity. This also proves the statement for every prefix of the word.

Take $m$ as large as possible with $C_0 w^{-m}\le N_0$, treating bounded $N_0$ separately. There are at most $50K$ uses of rule 3. Every run of rule 2 ending before the word ends costs at least $27w\epsilon_0$ in negative magnitude at its last step. In fact the absolute deviation is divided by $w$ and the sign determines the new center, remaining unchanged relative to that center while the run lasts. An exact tie stays a tie. Thus if the next point leaves both neighborhoods the last absolute deviation is at least $w\epsilon_0$. There are at most $1+K/(27w\epsilon_0)$ runs of rule 2. A whole such run is specified by its length, initial center and sign including the tie convention. The intervening zero runs have arbitrary lengths. The number of possible words is polynomial in $m$.

For a fixed word, reconstruct the initial point by iterating $y\mapsto \{S(y)-j\rho\}$ backwards. Each map is injective on $[0,1)$ and introduces at most one cut in the composite, since the preceding composition is injective. Thus at most $m+1$ intervals of length at most $w^m$ suffice, allowing endpoints. This proves the covering assertion.

For a limit along increasing lengths use diagonal extraction of the symbols, the special centers and signs, and all finite-depth coordinates on their closed intervals. The resulting infinite word is eventually zero or eventually in rule 2. In the former case the tail coordinate is $R$, the only point in every closed $S^m([0,1])$. In the latter case the tail has zero deviation by the expansion factor $1/w$, so it belongs to $\{A,B'\}$. Both orbits in (3) are preserved as a union by backward reconstruction. Indeed $A=D B'$, $S(R)=R$, $S(B')=D^{-7}B'$ and multiplication by $w$ preserves $\mathbb Z+\mathbb Z\rho$ since $w=1-2\rho$ and $\rho^2=3-6\rho$. Neither orbit reaches an integer, since $R$ and $1-R$ do not belong to that additive group. Thus endpoint limits in reconstruction do not introduce new points. This proves the return statement.

## 3. How many returns can be used on the finite grid?

We now relate (1) to (5). Use the discrete primitive $P_m$ and $c_1$ of [EvenReturns §§2–4](EvenReturns.md). Their argument through (9) applies for the present bound in (1), as detailed at the beginning of [ExtraRows §2](ExtraRows.md). In particular the first-half primitive values differ from each other by $O(1)$, the physical positions tend to the minimum set of $\Phi$ away from all walls, and
$$
 \begin{aligned}
     a_m&=(2m+1)/N\bmod1,\qquad f(v)=\{v\}-1/2,\\
     v_0(v)&=f(v)+2f(v+z)+f(v+2z),\\
     w_m&=(P_{m+Z}-P_m)/c_1-v_0(a_m)=o(1)
 \end{aligned}
$$
at each median. Using $z$ in (2) in place of $Z/N$ changes $x_i$ by $O(1/N)$. The two endpoints require $m_i$ within a bounded error of a multiple of $k$ if $x_i$ is within $O(1/N)$ of the endpoint, by $Z/2\equiv0\bmod k$ and $e=hz-p$. In fact the distance from either endpoint is $\gg 1/k$. This proves the stated strict range. Also $x_i\notin\mathbb Z+\mathbb Zs$ since $e$ multiplies this ring into $\mathbb Z+\mathbb Zz$ by $se=c-qz-e$, whereas $a_m$ is rational and nonintegral.

We need a rate in EvenReturns (7). Uniformly for a median $m$ and $|j|\le 2\sqrt k$, writing $l'=m+jZ$, we have
$$
  \frac{P_{l'+Z}+P_{l'-Z}-2P_{l'}}{c_1}
     =v_0(a_{l'})-v_0(a_{l'}-2z)+O(k^{-1}\log k).               \tag{6}
$$
Here are the error bounds for the staircase computation in [InfiniteJumps §§4–4.2](../square/InfiniteJumps.md) with both grid parities as in [FourOrbits §4](FourOrbits.md).

* On each horizontal or vertical segment of $O(k)$ consecutive two-steps the discrepancy in **count** on any circle interval is $O(\log k)$, uniformly also on every subsegment. The steps $Z/N,(2-Z)/N$ differ from $z,-z$ by $O(k^{-2})$. For the irrational rotation of bounded type, decompose the length into $O(\log k)$ denominator blocks, each with bounded discrepancy by comparison with its rational grid. Moving the endpoints by $O(1/k)$ absorbs the step errors.
* Apply summation by parts to the dispersed mixed differences. The sum of the maximum and the variation is $O(k^{-2})$ on each of $O(k)$ ordinary rows and $O(k^{-1})$ on each of a bounded number of parallel segments in the wall strips, by the two-step cancellation of InfiniteJumps §4.1. This gives error $O(k^{-1}\log k)$ from arc length times total. At corners the direction averages differ from their limiting integral by $O(1/k)$. Indeed a cellwise Riemann comparison uses the derivative bound $C/|x|$ off a ball of radius $O(1/k)$, boundedness in that ball and $O(k)$ boundary cells. All bounded shifts of these averages before reflection cost $O(1/k)$ as well. Thus the corner increments have errors $O(1/k)$ and the total dispersed sum is $O(1/k)$ since the main corner increments cancel.
* The mixed primitive has mean zero. Integrating the error in the partial sums to set its constant costs the same order, with $O(1/N)$ for moving finitely many breaks by bounded grid steps. Comparison with the horizontal second difference costs $O(1/k)$ at interior positions by the two increments in InfiniteJumps §4. The indicated $l'$ remain away from walls since one $Z$ step is physically $(2,0)$. The merging of corner steps and use of $z$ in place of $Z/N$ cause no break crossings at these positions by EvenReturns §3. This gives (6).

In particular $w_{m+jZ}=w_m+O(|j|\log k/k)$ in the indicated range. We may also replace $a_{m+jZ}$ in each summand by $a_m+2jz$ modulo one. Indeed the change is $O(|j|/N)$ and the distance to every break is $\gg 1/k$, by the same wall argument. Hence
$$
   \frac{P_{m+jZ}-P_m}{c_1}
        = j w_m+\sum_{l'=0}^{j-1}v_0(a_m+2l'z)
                            +O(j^2\log k/k).                     \tag{7}
$$

There is a common lower bound
$$
      P_{m+jZ}-P_m\ge-C',\qquad P_{m+j}-P_m\ge-C'
                           \qquad(|j|\le\sqrt k).                \tag{8}
$$
To see this, take either shifted position as a source. It still approaches the physical minimum set and has $w=O(1)$. For the first this follows from (6), and for the second the increments of $P_{l'+Z}-P_{l'}$ are $O(1/k)$ by the interior direction estimate. Starting at the source use a bounded number of horizontal shifts for each of $r$ placements to aim at fixed strictly increasing interior targets as in EvenReturns §3. These shifts cost $O(1)$ each by the same curvature estimate, which applies at the new source too. Half-periods fix the lifts without changing the primitive. The resulting entire-atom packing at $t^0$ has the equality estimate of EvenReturns (5). Since the original first-half primitive values differ by $O(1)$, a saving exceeding a fixed constant would contradict (1) by that formula. This proves (8). The constants are uniform, since any countersequence could undergo the same extractions.

The sum in (7) is $O(\log k)$ for $|j|\le\sqrt k$ by bounded type of $2z$ and bounded variation and zero mean of $v_0$. Using the two signs of $\lfloor\sqrt k\rfloor$ in (8) gives
$$
                         |w_m|=O(k^{-1/2}\log k).
$$
Now (7)–(8) bound the oriented sums of $v_0$ below by a constant for $|j|\le\sqrt k/\log k$. Induce on the interval of (2) by EvenReturns (9). Each induced step uses at most $q+3h$ shifts, also for inverse steps. The induced summand differs from (4) by the increment of
$$
                   he x^2-(2+4i)e x-H(x),
$$
a bounded function. We obtain (5) with one fixed $K$ and $N_0=\lfloor\sqrt k/((q+3h)\log k)\rfloor$. This proves the limit claim. For the quantitative claim use just the first $\min(N_0,\lceil1/\epsilon\rceil)$ tests in each direction and subdivide by a bounded factor if needed. For fixed $\epsilon$, the same finite closed cover then works for all sufficiently large grids, hence also for the closure of the limit set. This proves Theorem 1.

## 4. Counting indices

Write $\Psi_m=P_m-P_{m-1}$. At a median,
$$
                             |\Psi_m|\le C'/\sqrt k .
$$
Indeed take $j=\pm\lfloor\sqrt k\rfloor$ in the second inequality of (8) and use $\Psi_{m+i}=\Psi_m+O(|i|/k)$ in the interior. In coordinates $(m/M,m/k)\bmod2$, $\Psi_m$ is within $O(1/k)$ of $\psi=2\mathcal U_x+(2/s)\mathcal U_y$ by the Riemann comparison above, where $\mathcal U$ is the even reflection of the mean distance from the unit square. The Hessian is bounded away from the walls in the sense of a uniform upper bound on its norm, and
$$
 \left(\frac12\partial_x+\frac{s}{2}\partial_y\right)\psi
   =\mathcal U_{xx}+\mathcal U_{yy}+(4/s)\mathcal U_{xy}
   \ge 2\operatorname{arsinh}1-(4/s)(2-\sqrt2)>.4.              \tag{9}
$$
In fact the trace is the integral of inverse distance and is smallest at a corner by sliding the two integration intervals in turn. For the mixed derivative cancel opposite signs successively in both variables. The remaining integral in absolute value is bounded by that of $uv/(u^2+v^2)^{3/2}$ on the unit square, equal to $2-\sqrt2$. The argument works on every reflected tile.

Tile the unfolded integer rectangle by boxes of side $\sqrt k$, allowing shorter end boxes or comparable side lengths. The union of the boxes meeting our indices has normalized area $O(1/\sqrt k)$, by the bounded gradient of $\psi$ there and slicing along (9). Thus $O(\sqrt k)$ such boxes suffice. In any one box write the indices as $m+p'+jZ$ relative to one of them. Here $p'$ is the vertical difference and $2j+p'$ is the horizontal one, so both $|p'|,|j|=O(\sqrt k)$. The angle $a$ equals $a_m+2jz+O(k^{-3/2})$ modulo one. The centers for distinct $j$ are separated by $\gg k^{-1/2}$ by bounded type. Apply Theorem 1 at resolution $k^{-1/2}\log k$ and use (2) for the fixed number of position labels. Each covering interval permits $O(\log k)$ integers $j$, with $O(\sqrt k)$ choices of $p'$ for each. This gives both bounds of Theorem 2.

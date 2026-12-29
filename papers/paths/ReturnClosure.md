# Finite closure under reciprocal returns

The two scales in [DensePairs (1)](DensePairs.md) need not be separated in advance. We prove an arithmetic finiteness lemma for successively adjoining the intermediate returns that fall in narrow angular gaps. The number of admissible returns at one step is easy to bound. The issue is that an added position can create new narrow gaps and new short returns in turn.

## 1. The rule

Work with sequences, writing $a\prec b$ for $a/b\to0$, and use $\|\cdot\|$ for distance to $\mathbb Z$. Let $U\to\infty$ and let $\zeta$ be a possibly varying circle step such that, for nonzero integers $d=O(U)$,
$$
                         |d|\,\|d\zeta\|\ge c_0>0.                \tag{1}
$$
For each fixed implied constant the lower bound is required eventually, with the same $c_0$. On the grids of DensePairs take $\zeta=Z/N$ and $W\le U=o(k)$. Indeed $T/N=z+O(N^{-2})$, $Z=T+1$, $U^2=o(N)$ and $z$ is badly approximable. The step $T/N$ works too.

Call positions on the circle **equivalent** when one has the form
$$
                     Y=X+e\zeta+O(1/U)\pmod1,\qquad e=O(1)       \tag{2}
$$
for integers $e$. Start with $m$ positions. Use any four old positions $A,B,C,D$, allowing repetitions and bounded integer translates by $\zeta$. Suppose
$$
 \begin{split}
     &1\prec |j|\prec U,\qquad B=A+j\zeta+O(1/U)\pmod 1,\\
     &1/U\prec v=\|C-D\|,\qquad |j|v=O(1).                         \tag{3}
 \end{split}
$$
Here $j$ is an integer and $v=o(1)$. Allow a new position $P$ if, for an integer $d$,
$$
 \begin{split}
     &P=A+d\zeta+O(1/U)\pmod1,\qquad
                   \operatorname{dist}(d,[0,j])=O(1),\\
     &\operatorname{dist}(P,[C,D])=O(1/U).                       \tag{4}
 \end{split}
$$
Use the interval with endpoints $0,j$ in either order and the short circular arc in the second line. In that line one may first translate $P$ by a bounded integer multiple of $\zeta$, since we already allow this for $C,D$. Only add a position inequivalent to every one already on the list.

**Theorem 1.** The process cannot have infinitely many steps. This holds even allowing further subsequences as the positions are chosen, provided distinct classes stay distinct on further subsequences. In particular one can obtain, after extraction, a finite list closed under (3)–(4) up to (2), in the sense that every such candidate on a subsequence is equivalent to a listed position on a further subsequence. Constants in the rule need **not** be uniform over the steps.

We give details of the sequence convention. One may extract so that at each step, for every pair of current positions and fixed integer translate, their distance divided by $1/U$ has a limit in $[0,\infty]$. Bounded integers in the choices may be fixed by extraction. A new inequivalent class thus remains new, taking infinite limits for the comparisons to all earlier classes. If an infinite iteration is possible, a diagonal subsequence preserves all these facts and (3)–(4) at each fixed step. Conversely, to obtain a closed list one can keep choosing an absent class whenever there is such a choice even on a further subsequence, with these extractions. The theorem forces termination. This argument gives existence of a finite list, without prescribing its size effectively.

## 2. Dividing the range of scales

Assume an infinite iteration. Write $s=|j|$ at a step. For scales $1\le a\prec b\le U$ use the equivalence relation
$$
 X\sim_{a,b}Y
       \quad\Longleftrightarrow\quad
       Y-X=e\zeta+O(1/b)\pmod1\quad\text{for an integer }e=O(a).
                                                                    \tag{5}
$$
We will only need finitely many dividing scales. Extract so ratios of the countably many scales $1,U,s,1/v$ have limits in $[0,\infty]$ and equivalences used below persist. To see the latter convention directly, for each pair and $a,b$ take a limit of
$$
                  \min_{e\in\mathbb Z}
             \max\big\{|e|/a,\ b\|Y-X-e\zeta\|\big\}.
$$
The minimum exists. Thus a finite limit is precisely (5).

Start with the range $[1,U]$. Maintain a partition into ranges $[a,b]$ for which every position already constructed is equivalent in (5) to some **initial** position, which can depend on the range. For a new step and such a range, if $s=O(a)$, use $A$. If $v=O(1/b)$, use $C$. In either case the property continues. Otherwise
$$
                 a\prec s,\qquad 1/b\prec v,\qquad
                 s\prec b,\qquad v\prec1/a,                      \tag{6}
$$
where the last two follow from $sv=O(1)$. Split into $[a,s]$ and $[s,b]$. The new point uses $C$ on the first range and $A$ on the second. The equivalences for all preceding positions persist on both, since each new relation is coarser than (5).

On **each child** the number of equivalence classes among the $m$ initial positions has decreased strictly. Indeed $A,B$ are inequivalent for the parent. Otherwise the difference $j-e$ for an $e=O(a)$ would be of order $s$ with residue $O(1/b)$, contrary to (1). They become equivalent on $[s,b]$. Also $C,D$ are inequivalent for the parent. A possible shift $e=O(a)$ would have $\|e\zeta\|\le v+O(1/b)=o(1/a)$, forcing $e=0$, which contradicts $1/b\prec v$. They become equivalent on $[a,s]$. Passing to their respective initial representatives proves the strict decrease. Bounded translates do not affect these relations.

Thus the binary subdivision has depth at most $m-1$ and after finitely many steps its leaves are fixed. For each final range every position in the infinite list belongs to one of its initial classes.

## 3. What happens at a dividing scale

Equal classes on adjacent ranges need not alone give the same class on their union. A return of length comparable to the common endpoint can have reciprocal size. We control this ambiguity using **both** interval inclusions in (4).

Fix any dividing scale $r$, so $1\prec r\prec U$. On our list define two relations by the existence of representations
$$
 \begin{array}{ll}
  Y-X=e\zeta+\epsilon\bmod1,\qquad e=O(r),\quad \epsilon=o(1/r)
                                                   &\quad(\mathrm{x}),\\
  Y-X=e\zeta+\epsilon\bmod1,\qquad e=o(r),\quad \epsilon=O(1/r)
                                                   &\quad(\mathrm{y}).
 \end{array}                                                       \tag{7}
$$
Each is an equivalence relation. For the first, the integer is unique eventually by (1) applied to differences, and for the second the same is true. The small real residual is then unique as well. On each class of the first relation choose an origin and assign a real coordinate $X_r$ with
$$
                        X_r(Y)-X_r(X)=\lim e/r.
$$
For the second relation choose origins and use
$$
                        Y_r(Y)-Y_r(X)=\lim r\epsilon .
$$
Indeed the representations add on triples and (1) ensures uniqueness also for those sums. One may use diagonal extraction for all the limits. More explicitly, include bounded translates in the countable list, take a representation for each related pair, then extract limits. No assertion of uniqueness between different classes is needed. Both coordinates are invariant under bounded translations and errors $O(1/U)$ when the corresponding labels are on the list.

**Claim.** Each coordinate stays between its smallest and largest values on the initial positions.

For $X_r$, if $s=O(r)$, the two rank endpoints and the new position are in one class of the first relation. Their differences from $A$ are $\lim j/r$ and $\lim d/r$ respectively. Thus the new value lies between the old ones. If $r\prec s$, then $v=o(1/r)$, so the new position has the same $X_r$ value as $C$. For $Y_r$, if $v=O(1/r)$, use the second line of (4) in the second relation, since $r/U\to0$. If $1/r\prec v$, then $s=o(r)$, so the new position has the same $Y_r$ value as $A$. This proves the claim by induction. The argument also shows why allowing arbitrary bounded **multiples** of the two intervals instead of bounded endpoint errors would require another justification.

## 4. Joining the ranges

Use as a signature the class among initial positions for each leaf, and bins of width $\delta>0$ for both coordinates of §3 at each dividing scale. There are finitely many signatures by §2 and the claim. Choose $4\delta^2<c_0$.

Two positions with a common signature are equivalent on the whole range $[1,U]$. To prove this join the leaves upwards in the tree. Suppose the positions agree in (5) for $[a,r]$ and $[r,b]$. Write their difference as $e_1\zeta+\epsilon_1$ and $e_2\zeta+\epsilon_2$ respectively, modulo one. The first representation satisfies $(\mathrm{y})$ of (7) since $a\prec r$, and the second satisfies $(\mathrm{x})$ since $r\prec b$. Thus
$$
             \lim |r\epsilon_1|\le\delta,\qquad
             \lim |e_2|/r\le\delta .
$$
Together with $e_1=o(r)$ and $\epsilon_2=o(1/r)$ these give eventually
$$
         |e_2-e_1|\le2\delta r,\qquad
         \|(e_2-e_1)\zeta\|\le 2\delta/r .
$$
Equation (1) forces equality of the integers. Use the smaller rank bound and the smaller residual bound to obtain (5) for $[a,b]$. This proves the assertion, including the case of a tree with just its root. Now (5) at the root is (2), contradicting infinitely many new classes. $\square$

### Replay

~~~sh
python3 -B scripts/peak_paths/return_closure.py
~~~

For a synthetic example put $(2+\sqrt3)^n=a_n+\sqrt3\,b_n$. For the seed norm $D_*$ of this check the rank $D_*b_n$ has residue $-(2-\sqrt3)^n$ for the limiting step by [PellComparison §2](PellComparison.md). Use ternary digits on separated powers. A last differing digit determines the rank scale and a first differing digit the angular scale. Equality on the **open** range of digit indices $(i,j)$ models (5) at the two corresponding ranks. Indeed any digits at or below the lower index may be paid in rank, and digits at or above the upper index in angular error. Conversely for differing digits in the interior, the interior rank difference is larger than the lower rank and little-oh of the upper rank as the powers separate. A second representation would contradict (1).

In this example splice a common higher suffix and a common lower prefix when the opposite digits at the dividing index are zero and two on both pairs. Insert a one there. The script checks the finite integer inequalities in the two intervals directly on twelve Pell grids, with exponents eight apart. It verifies 22,233 insertions, including 628 after the first pass, and 689 range splits. In the 144 initializations there are 32,035 excess words over the number of distinct final leaf signatures before recording boundary digits. The augmented signatures separate every list. These finite tests illustrate the ambiguity and its correction. The analytic proof allows arbitrary angular input, including labels without a digit description.

# Sparse paired cuts at a prescribed pressure resolution

There is a way to retain the physical pairs of [PairedCuts](PairedCuts.md) even in the case of fully concentrated minimizing cuts. It gives a uniform approximation by a short list of convex quadratics in the law. The integer sites of the paired cuts need **not** have uniformly separated limits, and there is no genericity assumption on the contacts between short intervals.

## 1. Result

Use the fixed seed, extraction bounds and support radius of [StepRecovery](StepRecovery.md). All estimates below are uniform in the admissible cumulative law $u$ at the given centers $C$. Write
$$
 D=D_k(u),\qquad \mathscr P=\mathscr P_\infty(C,u),\qquad
 N=2Mk\asymp k^2 .
$$
These are the ordinary signed integral at the actual angles, and the unboxed paired optimum. Constants can depend on the fixed data. Use a positive integer $m$ as an accuracy parameter, independent of the chain sizes. All logarithms are natural.

**Theorem 1.** For $1\le m\le k$ there is a lower envelope $P_m(u)$ of at most
$$
             \exp\{C m^2(\log(2m)+\log\log(3k))\}                 \tag{1}
$$
quadratics, each a sum of squares of affine forms plus a constant, with
$$
                    |\mathscr P-P_m(u)|\le C/(km).               \tag{2}
$$
The list is for a **given tuple of centers**. Each member is a constant plus a nonnegative linear combination of the original signed row fees $f_b(u)$. The envelope uses the same list for all laws at the tuple. Before reducing the integer hulls to vertices one can use finitely many mixed linear programs with $O(m^2)$ variables and inequalities each and $\exp(O(m^2\log(2m)))$ choices of discrete order data. Only their objective coefficients need the law.

For example, taking $m=\lfloor\sqrt{\log k}/\log\log k\rfloor$ gives $k^{o(1)}$ quadratics and error $O(\log\log k/(k\sqrt{\log k}))$. The ordinary pressure alone is only known to within $O(1/k)$ in general.

We prove a statement on the **support of every minimizing paired test** first. It explains the exponent two in (1). If $\mathscr P-D$ exceeds a sufficiently large multiple of $1/(km)$, all but $O(m/k)$ of the cut mass of every minimizer is on $O(m^2)$ individual grid samples, in explicit pairs near marks. The remaining mass can be compressed with the same bound on support while preserving every row coefficient exactly. This changes the order inequalities by $O(1/(km))$. It is important here that the size of the error in pressure can be estimated by the **maximum** order violation, without a factor for the number of samples.

## 2. The reserve alternative and concentration on grid pairs

Keep all the marks and lifts of [ReserveCuts §1](ReserveCuts.md), including zero weights. The ordinary events $I$ and the assignments $\mathcal A$ give the minimum $g_I$ of the costs $Q_{\mathcal A}$ on each event. Let
$$
 E_m=\min\Big(\{B_0\}\ \cup\
    \{ Q_{\mathcal A}-g_I:\ |I|\ge A/k,\
               \sup_I \ell_i\ge m/k\ \text{for some internal cut }i\}\Big).
$$
Here $\ell_i$ is the distance between the two neighboring assigned times, allowing outer endpoints, and $B_0\ge 1$ exceeds all absolute differences of costs. By ReserveCuts (3) and the uniform wall bound there is a constant $C_0$ such that
$$
             \mathscr P\le D+C_0 E_m/k+C_0/(km).                 \tag{3}
$$
First choose $C_0$ for the threshold $A_0$ of that note and then take $A\ge\max(A_0,C_0)$, which can only increase the right side. The wall bound also follows by using the ordinary minimum away from the heights within $4k/E'$ of a mark at either end and using common walls on the remaining heights. We have $E'=Ne'\asymp N$. In particular
$$
                              D+C_0 E_m/k                         \tag{4}
$$
is the minimum of a bounded number of nonnegative combinations of the fees plus constants. For a listed assignment replace $|I|g_I$ in $D$ by
$(|I|-C_0/k)g_I+(C_0/k)Q_{\mathcal A}$, and for the dummy term just add $C_0 B_0/k$.

Use integer vertex times in [PairedCuts §§1–3](PairedCuts.md). In slot $i$ such a vertex is $I'=O_i+n\bmod N$ at $n/E'$, where $O_i=(i+1/2)Z$, and the conjugate is $TI'$ taken in its own slot. Always use a bounded set of lifts, identifying $(i+h,n-E')$ with $(i,n)$. Let $\mathcal W_m$ consist of low vertices within $2m/k$ in this time coordinate of **any** lifted ordinary mark. Put
$$
                 \mathcal H_m=\mathcal W_m\cap T\mathcal W_m
                                      \cap\mathcal E ,
$$
where $\mathcal E$ is the set of eligible starts in PairedProgram.

**Lemma 2.** We have $|\mathcal H_m|\le C m^2$. If $E_m>1/m$, every minimizing paired test with cut amounts $\nu$ satisfies
$$
                        \sum_{I'\notin\mathcal H_m}\nu_{I'}
                                                      \le Cm/k.   \tag{5}
$$
Here and below a self-pair contributes a single amount.

**Proof.** In the sample circle $\mathcal W_m$ is contained in a bounded number of arcs of length $O(mk)$ in integer units. For one source and one target arc, subdivide the source into $O(m)$ blocks of at most $k$ successive starts. Within each block the images under $T$ have mutual circle distance at least $cN/k$. Indeed $T/N=z+O(N^{-2})$ with $z$ a quadratic irrational, so $\|dT/N\|\ge c/k$ for $1\le d\le k$. The target takes at most $O(m)$ such images per block. This proves the cardinality bound, even with coincident or overlapping arcs.

Represent the exact minimizer by cuts at heights as in PairedCuts (9)–(10). Discard the heights of length $O(1/N)$ used in [ChargedRows Lemma 2](ChargedRows.md), and all events $|I|<A/k$. Together they have length $O(1/k)$. On the other heights read the actual cuts as random ordinary assignments by (7)–(8) in that proof. In particular the charge divided between staggered steps of a row gives exactly its expected ordinary charge. The factor $\mathcal Q'_k e'/(\mathcal Q e)$ is $1+O(1/N)$. The integrated expected excess $Q_{\mathcal A}-g_I$ on the retained heights is at most $C/k$, by the wall bound and the bounded discarded costs. All excesses are nonnegative.

For clarity, in this reading every actual internal cut $n_i/E'$ belongs, up to $C/N$ at the ends, to the interval of length $\ell_i(x)$ of **each** ordinary assignment obtained from it. Indeed the mark at a lifted step has the integer comparison $v$ of ChargedRows (8) within a fixed number of steps of $E'\tau$. If assigned to a slot at most $i$ then $v\le n_i+i$, and otherwise $v\ge n_i+i$, including the empty-slot ties. The two exact outer cuts differ from the ordinary outer times by $O(1/N)$. Hence a cut outside $\mathcal W_m$ has $\ell_i(x)\ge m/k$ for large $k$ if at least one of its bounds is a mark. When both are outer bounds the length is $J>1$. Thus the presence of even one such cut forces excess greater than $1/m$. This has integrated probability at most $Cm/k$. Since there are boundedly many cuts at each height, the total amount off $\mathcal W_m$ is at most $Cm/k$. The exact support and equality between conjugates imply (5). $\square$

## 3. Compression with exact charges

Write $t_n=(n+1/2)/E'$. Keep the support and pairing constraints on $\nu$, and put $w=J_k$. In slot $i$ require
$$
           \sum_n\nu_{i,n}= B_{i+1}-A_i-w,\qquad
           U_i(t)=t-A_i-\sum_{n/E'<t}\nu_{i,n}
                         \quad(A_i\le t\le B_{i+1}).              \tag{6}
$$
Use the constant extensions $0,w$ on the left and right. The half-integer endpoint convention makes this exactly the increment equation of PairedCuts (4) on the midpoints. In particular the equality in (6) holds for every exact test. We relax the order inequality only. With $\delta=1/(km)$ use
$$
 \begin{split}
           U_i(t_n)-U_{i-1}(t_n)&\ge -2\delta,\\
           U_i(t_n)-U_{i-1}(t_n)&\ge 0
                  \quad\text{at every step of every fee group}.
 \end{split}                                                       \tag{7}
$$
Keep the exact physical pairs, their exemptions, nonnegative amounts and equal amounts on the two sides. Use at most $C_1m^2$ positive samples for a sufficiently large fixed $C_1$. Define $P^{\rm sp}_m$ as the minimum of PairedCuts (6) on these data, with $+\infty$ for an empty list.

**Lemma 3.** At every law,
$$
                P^{\rm sp}_m\ge\mathscr P-C/(km).                 \tag{8}
$$
If $E_m>1/m$, then $P^{\rm sp}_m\le\mathscr P$. In this case for **every** minimizing exact test there is a sparse one with the same values of $\alpha$ at all steps of the fee groups, where $\alpha=Ge'(U_i-U_{i-1})$ as in PairedCuts (5).

**Proof.** The summation identity PairedCuts (8) still holds, since it uses the increment equations, normalization and extensions. In that identity $\alpha$ vanishes at the centers and is at least $-2Ge'\delta$ everywhere. Test against a maximizing primal in the fixed box of PairedCuts (2). The sum of the nonnegative diagonal slacks off the centers is bounded by a constant. Indeed the increments sum to zero on the circle, the omitted center increments are bounded by the box, and $|\beta|+\sum|r_I|$ is bounded. The term with the horizontal pairs is nonnegative by exact pairing. After dividing by the positive objective scale, the error is $O(\delta+1/N)=O(\delta)$, proving (8).

For the other direction keep the exact amounts on $\mathcal H_m$, a union of whole pairs. By Lemma 2 the remaining mass is at most $Cm/k$. In each slot divide the ordered remaining samples into successive blocks of mass at most $\delta$, also allowing singletons of larger mass. Use at most $O(1+\text{mass}/\delta)$ blocks per slot. For example separate large atoms first, then take maximal successive blocks in each run, where any two consecutive blocks have combined mass greater than $\delta$. Further split at the prefix endpoints needed to evaluate (6) for **both** terms of (7) at every fee step, using the common lift. There are only boundedly many extra splits.

Prescribe the old total exactly on each block. The nonnegative variables are one amount per remaining eligible pair of positive old mass, with a singleton for a self-pair. The system is feasible and bounded. A vertex has at most as many positive variables as blocks, since otherwise the positive columns admit a nontrivial linear dependence with perturbations of either sign. This gives $O(1+m/(k\delta))=O(m^2)$ further samples. Each prefix sum has changed by at most $\delta$ and every required prefix is unchanged. This proves (6)–(7) and exact preservation of the fee coefficients. $\square$

Now set
$$
                   P_m=\min(P^{\rm sp}_m,D+C_0 E_m/k).            \tag{9}
$$
Both terms are bounded below by $\mathscr P-O(1/(km))$ by (3) and (8). For $E_m\le1/m$ the second is at most $\mathscr P+O(1/(km))$, since $D\le\mathscr P+O(1/N)$ by ChargedRows Lemma 2. Otherwise use the first term and Lemma 3. This proves (2).

## 4. Counting the quadratics

We give the details because counting all tuples of up to $C_1m^2$ samples on the circle would already cost a power of $k$ at fixed accuracy parameter. Put $b=\lceil C_1m^2\rceil+1$ in this section.

For each number of samples at most $b$, list their slot labels, pairing involution and time orders in the common lift. One can use representatives with $0\le i<h$, allowing the boundedly many neighboring lifts when comparing two slots. Each time $n_j$ is an integer variable. Conditions of being in low and in the chosen order are linear inequalities. The half-period shifts under lifting are the integer shifts of PairedCuts (use $-E'$ per turn of $h$ slots). The congruences
$$
                 T(O_i+n_j)=O_{i'}+n_{j'}\pmod N
$$
use one additional integer quotient per sample. For being physical require that $O_i+n_j+1$ has residue between $1$ and $M-1$ modulo $M$, also using an integer quotient. The bounded lists of excluded starts in each slot can be avoided by splitting into intervals, with the lifts chosen in advance. Require distinct samples, and permit zero masses.

For each comparison of successive slots list in order their support times, the endpoints, and the specified fee steps, allowing equalities. Between consecutive changes each of the two expressions in (6) is affine in the midpoint time, possibly constant. Thus (7) only has to be tested at the first and last midpoints of each nonempty piece and at the specified steps. Equivalently put boundaries in the midpoint **indices** at each change, including the first midpoint affected by each sample, and isolate specified indices by two adjacent boundaries. Order these integers with ties recorded. Use only bounded ranges containing the gaps since the outside differences vanish. The tests are linear inequalities in the masses and the integers with the order fixed. There are $O(b)$ consecutive comparisons, constraints and variables, and $\exp(O(b\log(2b)))$ order and label lists. This proves the mixed program assertion. The second inequality in (7) makes every individual objective a nonnegative combination of row fees.

For fixed integers the feasible masses form a compact polytope. List the bases for vertices by taking independent tight rows including the needed equalities. There are at most $\exp(O(b\log(2b)))$ choices in all. Substitution makes the masses affine in the integers and leaves $O(b)$ linear inequalities on the integers. Each objective coefficient is affine in the integers too. Hence for every law one need retain only vertices of the convex hull of the feasible integer vectors of each such list.

To bound their number, multiply all masses by $E'$ before substitution. All linear parts before substitution can be taken integral, bounded by a fixed power of $3k$, and the absolute right sides have the same bound. For example $E'w$ can remain real on the right. Include trivial polynomial bounds on all the integer times and quotients, supplied by the bounded lift and $N=O(k^2)$. After substitution and clearing a basis determinant the inequalities have integral left sides with entries and absolute right sides bounded by
$$
                              (3bk)^{O(b)} .
$$
This follows directly by the determinant expansion. Round right sides down, with inequalities oriented as upper bounds. At an integer point each slack is zero or lies in a dyadic interval $[2^j,2^{j+1})$ with $0\le j\le Cb\log(3bk)$. Two different integer points $x,y$ with the same slack classes cannot both be vertices. Indeed $2x-y$ is still feasible and integral, so $x$ is a midpoint of different feasible points. The count per list is at most
$$
                   (2+Cb\log(3bk))^{O(b)} .
$$
Multiplying by the number of lists and adding (4) proves (1). $\square$

## 5. Both traces and changes of optimizer

At a fixed tuple write $B_k(C,u)$ for the affine mean-offset price in StepRecovery. Use any common finite collection of tuples as in StepRecovery (2), and take
$$
    H_m(v)=\min_{C,u:\ P_m(u)\ge v} B_k(C,u)
$$
with value $+\infty$ if empty. Here the list defining $P_m$ is the one at $C$.

**Corollary 4.** For both traces in the loss range of StepRecovery there is a constant $C_2$ such that
$$
        H_m(d-C_2/(km))-C_2/k\ \le L\le\
                           H_m(d+C_2/(km))+C_2/k .                \tag{10}
$$
Moreover each tuple supplies at most the bound (1), with an enlarged constant, of possible active pressure levels for $H_m$. Between consecutive active levels $H_m$ is continuous and concave, even allowing arbitrary changes of winning tuple. One takes the right trace at the lower endpoint and the closed value at the upper one.

**Proof.** Equation (10) follows by inclusion of the pressure superlevel sets in StepRecovery (2), using (2) here. In particular the upper bound uses recovery with strictly greater separation. For the second assertion apply [PriceCurves §3](PriceCurves.md), using **one** cut value, the minimum over the list at a tuple. In the lift by one value variable, of fixed ambient dimension $b'$, a full-rank point has $b'$ independent active equations. For any specified choice there are at most a fixed number of such points. Indeed all are isolated in the common zero set, with a uniform bound by semialgebraic finiteness in fixed dimension and degree (also by the bound for nonsingular isolated solutions of a square polynomial system). The number of choices satisfies (1) after increasing its constant. The full-rank points suffice in the definition of active levels by the proof in PriceCurves. $\square$

This argument neither bounds the number of tuples by (1) nor transfers a jump of the approximating price to a jump of the square problem. In particular the pressure intervals of uncertainty in (10) could still contain continuous motions. Formula (1) controls the complexity *within* a tuple at the indicated resolution.

### Replay

~~~sh
python3 -B scripts/peak_paths/sparse_pairs.py
~~~

The seven synthetic tests on integer Pell grids use 239,460 samples in all and 209,728 positive starting amounts. They check the two-order equations, the slot totals, preservation of all 251 specified step coefficients, and the maximum prefix and order errors. The compression may produce negative coefficients away from the specified steps. SciPy suggests a sparse solution and the tests check the amounts and inequalities over the integers after doubling. The support size after compression can depend on the choice of vertex. These are checks of the compression argument with synthetic data. The estimate for minimizing tests in §2 uses the geometric assumptions there.

# A finite opening of the alternating cuts

When the projected width tends to an even record, [AlternatingCuts](AlternatingCuts.md) gives the sharp quadratic term in the side of a high-scoring packing. A fixed positive surplus in the width changes the answer. We give a continuous deformation of the alternating configuration which strictly improves that term. The deformation can use the same sites, including in the construction at a repeated slope of [OneResonance §7](OneResonance.md).

The change across the cut can have either sign. A small **decrease** of the horizontal displacement can earn vertical compression on a diagonal just as an increase can. To preserve the horizontal contacts we move the decreasing step along a horizontal lattice line. Before it reaches the edge of the allowed strip we increase the amplitude and start the next step.

## 1. Statement

Use $s=\sqrt3$, $\alpha=s/2$, $z_0=1/s$, $M=2m$, $z=k/M$, $k$ even and $0<g=\alpha k-m\to0$. Fix positive odd integers $p,q$ at an even record, including $(1,1)$. Put
$$
 \begin{gathered}
   D=p-qz_0,\quad \Delta=p-qz,\quad
   \beta=\frac{s q}{p+s q},\quad L_0=m+\beta g,\quad
   C_*=\frac{4pq}{(p+s q)^3},\\
   v(u)=\alpha-\sqrt{1-(1/2+u)^2},\qquad R(u)=v(u)-z_0 u .
 \end{gathered}                                                     \tag{1}
$$
Use the sites $(i/2,\alpha j)$ with $0\le i\le M,\ 0\le j\le k$ and $i+j$ of parity opposite to $(M-k+pM-qk)/2$. In the coordinates $x=i/M,\ y=j/k$ suppose the excluded sites contain every site within a fixed positive distance of two segments. The segments are the translate of $[-a,a]$ to the center and its horizontal reflection, where
$$
              a_x-z a_y=\Delta/2,\qquad
           0<a_x<1/2,\qquad |a_y|<1/4
$$
with fixed margins on the strict inequalities. The endpoints may vary with the grid. We use sufficiently large grids. By shrinking the distance we can suppose the buffered segments are in the interior.

**Theorem.** Start from the configuration on the remaining labels in [AlternatingCuts §2](AlternatingCuts.md), with either sign $\xi=\pm1$ at side $L_{\rm alt}$. There are constants $c>0$ and an integer $d\ge1$, independent of the grid size, and a continuous path indexed by $0\le\theta\le .01$ from that configuration to packings of separation at least one in sides
$$
    L(\theta)=m+qu,\qquad
    (q+p z_0)u+p(1+\eta)R(u)=g,\qquad
                     \eta=c\,\theta^{2^d}.                        \tag{2}
$$
The side decreases strictly. The displacement from the initial configuration has size $O(g\theta)$, also after scaling back to side $L_{\rm alt}$. Uniformly in $\theta$,
$$
 \begin{split}
 L_0-L(\theta)&= C_*(1+\eta)g^2+O(g^3),\\
 L_{\rm alt}-L(\theta)&= C_* \eta g^2(1+O(g)).
 \end{split}                                                       \tag{3}
$$
In particular, in the original physical square the minimum distance can be increased by at least $c' g^2\theta^{2^d}/m$ within displacement $C g\theta$. On rescaling the packings to the unit square every point of the path before its final parameter belongs to the strict right trace at $1/L(\theta)$.

**Application.** In the situation of [OneResonance §7](OneResonance.md), write $a'=j-1$ for the first of two rounds selecting the same positive slope $\beta$, and take $p,q$ from that choice. For a fixed $\delta>0$ depending on the strict margins there, (21) of that note extends to **every fixed**
$$
                   0<c_0\le C_*(1+\delta).
$$
In detail, for $\ell=L_0-c_0g^2$ both $F=F_n(1/\ell)$ and $F=F_n((1/\ell)+)$ satisfy
$$
             1+\left(\frac{\mathcal B(\ell)-F}{n}\right)_+
                                    \asymp m g^{\,2^{-a'}}.       \tag{4}
$$
This includes $a'=0$ with a sufficiently small fixed area deficit when $D<W_0$ and $W_1<D_{i-1}$ at the even record $i$. In (3) the improvement over $C_*$ can be extremely small. The proof gives no improvement bounded away from zero as the available width goes to zero.

## 2. Coordinates near a step

Use the index of [OneResonance §3.2](OneResonance.md). In the slab $\tfrac12+b\le y<\tfrac32+b$ it is initially
$$
      N_b=\sum_{\nu=0}^{q-1}
       \left\lfloor x-\tfrac12-\Delta/2-z(y-\tfrac12-b+\nu)
                   \right\rfloor-bp .
$$
The individual steps in that formula have coordinates
$$
 \begin{split}
      A&=y-\tfrac12-b+\nu,\qquad
      t=x-\tfrac12-h-\Delta/2-zA,\qquad
      \tau=t+2z(A-q/2),\qquad h\in\mathbb Z .
 \end{split}                                                       \tag{5}
$$
The step is at $t=0$. No site lies on it by parity. With subscripts $+,-,0$ denoting the three steps $(1,1),(1,-1),(2,0)$ in label coordinates,
$$
        \Delta_+(t,\tau)=(0,1/m),\quad
        \Delta_-(t,\tau)=(1/m,0),\quad
        \Delta_0(t,\tau)=(1/m,1/m).                               \tag{6}
$$
Fix a sufficiently small $w>0$. The neighborhoods $|t|\le 2w$ for different steps in a slab are disjoint by separation of the finitely many residues $\nu z_0$ modulo one. We change the formula only within $|t|\le w$.

Here are details about joins so that the values of $\tau$ can be used across them. At $y=\tfrac12+b+v'$ with $|v'|<1/4$ and
$$
               w_0=x-\tfrac12-h-zv',\qquad |w_0|<\Delta/2+3w ,
$$
use the formula of slab $b$ for $v'>(2a_y/\Delta)w_0$, and of slab $b-1$ for the reverse inequality. The line of switching is in the excluded buffer, including its small extension. At $|v'|=1/4$ the choice agrees with the ordinary slab if $w$ is sufficiently small. At the two lateral boundaries of the rule, $N_b=N_{b-1}$ on a neighborhood, since the unpaired terms differ by just the compensating period outside $|w_0|\le\Delta/2$. The unpaired steps are more than $w$ away there. For the common steps the index $\nu$ in slab $b-1$ changes to $\nu+1$ in slab $b$, so both $t$ and $\tau$ agree. Consequently the two formulas, even after the change below, agree on these neighborhoods. The original alternating values at zero parameter are unaltered by extending the rule. Every nearest pair outside the excluded set can therefore be checked by one local formula, also at the reflected coordinates. Near a step being changed, $|\tau|<L=3q+2$ by (5).

Put
$$
       c_0'=p-q-pq/2,\qquad
       P(r)=(r-c_0')/2+\xi(-1)^r/4 .
$$
At every increase in the resulting index $N$ by one, $P$ increases by one or zero. Under inversion $b\mapsto-b-2,\ \nu\mapsto q-1-\nu,\ h\mapsto-1-p-h$ in (5), hence $A\mapsto q-A$ and $(t,\tau)\mapsto(-t,-\tau)$. The join rules are interchanged. The index changes to $2c_0'-N$, so $P$ changes sign and steps of size one correspond to steps of size one. Under $(x,y)\mapsto(x+2,y)$ or $(x,y+2)$ the index changes by $2q$ or $-2p$, respectively, and the step coordinates do not change.

## 3. The folding rule

Use $N_*$ equal stages on $[-L,L)$, with $N_*>20L/w$. Let $\tau_i$ be the left endpoint of stage $i$, numbering from 1. Set
$$
     H_{N_*}=\theta,\qquad \lambda_i=(H_i/3)^2,\qquad
     H_{i-1}=\lambda_i/2\quad(i>1),\qquad
                 \eta=\lambda_{\lceil N_*/2\rceil}.
$$
This gives (2) with $d=\lfloor N_*/2\rfloor+1$. For $\theta>0$,
$$
              0<\lambda_i<H_i,\qquad 2H_i=\lambda_{i+1}
                   \quad (i<N_*) .
$$

Define two fields $P_1,P_2$, ordinarily $P(N),(1+\eta)P(N)$. At a step of size one, inside $|t|\le w$ use the lower plateau values of these fields plus the following pair $(F,G)$. For $t<0$, with $\tau$ in stage $i$, take
$$
 (F,G)=
 \begin{cases}
   (0,0)                  & t<-.8w,\\
   (\lambda_i,0)          & -.8w\le t<-.6w,\\
   (H_i,0)                & -.6w\le t<-.4w+\tau-\tau_i,\\
   (\lambda_i,4\lambda_i) & -.4w+\tau-\tau_i\le t<0 .
 \end{cases}                                                       \tag{7}
$$
For $t>0$ use
$$
                 (F,G)(t,\tau)=(1,1+\eta)-(F,G)(-t,-\tau).
$$
Thus $P_1,P_2$ are odd under simultaneous inversion. Their changes under the double periods are respectively $q,-p$ for $P_1$ and $(1+\eta)q,-(1+\eta)p$ for $P_2$. At $\theta=0$ they both equal $P(N)$.

We verify three facts about the increments in (6).

1. Along the $+$ step, $\Delta_+P_1\ge0$ and $|\Delta_+P_2|\le C\Delta_+P_1$. In a stage at fixed negative $t$, the only possible change is from the last pair in (7) to the third. It increases $F$ by $H_i-\lambda_i$ and decreases $G$ by $4\lambda_i$. At a stage change within $-.8w\le t<0$, the new $F$ is at least twice the old $F$, and $0\le G\le4F$ for both states. The rest is constant. The complementary prescription gives the same conclusions at positive $t$.
2. Along the horizontal step $\Delta_0 P_1\ge0$. Indeed in a stage the transition from the third to the fourth pair in (7) moves at speed one, so the ray $(t,\tau)+(r,r)$ cannot cross it in the decreasing direction. The other transitions are increasing. The change of stage does not decrease $F$, and across $t=0$ there is a positive increase. This argument on the open half-strips with the prescribed values at equality works as well under inversion. At a stage endpoint one may first compare the one-sided values at the same $t$.
3. Along the $-$ step write $b_1=\Delta_- P_1,\ b_2=\Delta_- P_2$. For all small $u>0$,
$$
                            R(u)b_2\le R(ub_1).                   \tag{8}
$$
Indeed $r\mapsto R(ur)/R(u)$ on $[-1,1]$ is at least $3r^2/4$ and has absolute derivative at most 3 by (1) and $R(t)=4t^2/(3s)+O(t^3)$. At fixed $\tau$ adjacent nontrivial transitions are separated by at least $.1w$, so each elementary step meets at most one. The ordinary small rises have $b_2=0$. At a decrease $b_1=\lambda_i-H_i,\ b_2=4\lambda_i\le 3(H_i-\lambda_i)^2/4$. On crossing zero take $i,i'$ for the stages of $\tau,-\tau$. At least one is at least $\lceil N_*/2\rceil$ even if $\tau$ is a stage endpoint. Consequently
$$
  b_1=1-\lambda_i-\lambda_{i'},\qquad
  b_2=1+\eta-4(\lambda_i+\lambda_{i'})\le1-3(1-b_1).
$$
Use the derivative bound at 1. This proves (8), including at zero parameter by direct substitution.

## 4. Exact distances and scores

Write $P_{j,\pm}=P_j(x,\pm y)$. The physical displacement is
$$
  U=u(P_{1,+}+P_{1,-}),\qquad
  V=z_0u(P_{1,+}-P_{1,-})+R(u)(P_{2,+}-P_{2,-}).                 \tag{9}
$$
For a rising rightward edge the reflected argument undergoes a $-$ step. Accounting only for that argument, the edge has components
$$
                 (1/2+u b_1,\ \alpha-z_0 u b_1-R(u)b_2).
$$
Both are positive and by (8) the second is at least $\sqrt{1-(1/2+u b_1)^2}$. The other argument can only increase both components by fact 1 and $R(u)=O(u^2)$. For a descending edge reflect the computation. A horizontal edge has projection at least one by fact 2. All other pairs start at least $\sqrt3$ apart and all displacements are $O(g)$. Oddness and the double periods put boundary sites on the four walls by (2), exactly as in AlternatingCuts. Other labels have fixed inset in the corresponding coordinate.

The left side of the equation for $u$ in (2) is strictly increasing near zero, with derivative $q+p z_0+O(g)$ at the solution. In particular $u=g/(q+p z_0)+O(g^2)$. Expansion gives the first line of (3). Differentiating in $\eta$ gives
$$
               -\frac{dL}{d\eta}
                 =\frac{q p R(u)}{q+p z_0+p(1+\eta)R'(u)}
                 =C_*g^2(1+O(g)).
$$
This proves the relative estimate, including arbitrarily small positive parameters. For any fixed site the stage and the case of (7) are independent of $\theta$. Thus all moves are continuous, and differ from the original moves by $O(g\theta)$ by (7) and (9). Rescaling to side $L_{\rm alt}$ costs $O(\eta g^2)$ in position, and gives distance at least $L_{\rm alt}/L(\theta)$. The trace assertion follows by approaching any $\theta<.01$ from larger parameters. The change of the score in the unit square is $O(n^2g\theta/m)=O(nmg\theta)$ since $n=O(m^2)$. This proves the theorem. $\square$

For (4), use the two buffered segments inside $S_{a'}$ provided by [OneResonance §3.1](OneResonance.md). For $a'>0$ put back the earlier marked vertices outside $S_0$ as in its §7, with the same moves at every $\theta$. The comparison there of an earlier vertex with an exterior vertex uses only the uniform bound $O(g)$ in (9). The internal marks are away from all walls. Select the same high-potential labels throughout. At the final parameter $\eta_*=\eta(.01)>0$ take $\delta=\eta_*/2$. By (3) the packing has strict slack in side at all the requested $\ell$, and on the unit square the score comparison of that section gives the upper bound on the deficit. For its lower bound use the period inequality for $a'=0$ or the strictly larger preceding slope in the shifted comparison of that note for $a'>0$. Both apply to arbitrary competitors. This proves (4). $\square$

## 5. Finite checks and limitations

Run from the repository root

~~~sh
g++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover scripts/weighted_flux/folded.cpp -o /tmp/folded
/tmp/folded
~~~

The tests use the three records $(1,1),(3,5),(11,19)$, both alternating signs, inclined cuts and integer coordinates for all strip boundaries. The stages use rational endpoints. The symbols for the amplitudes preserve their ordering without evaluating the very small powers. There are 41,115,336 edge tests counting both phases. These check the wall identities, monotonicity along the first and third directions and the allowed types of changes in the second direction. The analytic estimates (8)–(9) prove the length inequalities.

The deformation supplies an upper bound on the opening power. Sharpness of that power and the optimal coefficient at positive surplus have not been assumed. In particular this comparison neither implies continuity at a global maximizer nor rules out jumps from other packings.

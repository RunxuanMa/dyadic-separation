# A strict packing beyond a binary reference spacing

We construct a strictly feasible packing even when the reference spacing is the endpoint of the *limiting* problem. The device is to use three consecutive sites through a corner. Their small tails create strictly favorable **sums** of diagonal inequalities at many separately chosen phases. Correcting the individual inequalities requires checking the signs of the horizontal errors.

## 1. A placement of the sites

Use the group, step $(h,p)$, $A_*,A,H=gh,u$ and array notation of [StrictLinks](StrictLinks.md), with $H\ge3$. In this construction we only need $L>0$. All constants can depend on the fixed orbit and step.

**Theorem.** For every sufficiently large grid there is a packing with zero wall retreats and enlarged separation at least
$$
                         \sqrt{u^2+2B\gamma/N^2}                   \tag{1}
$$
for some fixed $\gamma>0$.

Take site $0$ at the origin and prescribe the high lengths in successor order
$$
 s_{-1}=s_0=0,\qquad s_i=\delta/(H-2)\quad (i\ne-1,0\bmod H).
$$
Starting there use $X_{i+1}=X_i+T_\infty-(0,s_i)$. This closes since the total circle advance is $hz-\delta=p$, and $X_{-i}=-X_i$. On each layer the advance in $g$ steps is $z-S_i$, $S_i=\sum_{a=0}^{g-1}s_{i+a}$. The $h$ values of $S_i$ there have sum $\delta$. To check the ordering when $h\ge2$, label the sites on that layer so the $g$-step move adds $p$ modulo $h$, and denote the $S_i$ in this labeling by $S'_j$. The gaps
$$
                   L+\sum_{a=1}^q S'_{j-ap}
$$
are positive and sum to one. They give the desired $p$-step displacements. Indeed the difference of consecutive $p$-step displacements is $S'_j-S'_{j+1}$ by $qp\equiv-1\bmod h$, and their sum is $p$. In particular the gap ending at $X_i$ is at least $L+S_i$. For $h=1$ the gap is one and $L=1-z$. Thus each high interval immediately before $X_i$ has at least $L$ of low space before it. There are just two zero high lengths, both at the prescribed chain.

Use centers $-Q,0,Q$ at the chain, whose offsets along $P$ will be distributed below. Round all other sites to mass indices respecting $I\mapsto-I-P$. For a second fixed site when $H$ is even use the two half masses at $C-P,C$, $C=(H/2\bmod g,pN/2\bmod N)$. The index $C$ has order two and $\mathcal I C=C$ by the physical interpretation. All high lengths away from the two zero ones have order $N$ in steps. Construct $f^0$ by averaging the signed-interval rule of [CornerScale §3](CornerScale.md) for these masses with the distributions next specified. Its $P$ differences are $x^0-hA/N$, with the mass of each site equal to $A$, and it is odd. The supremum of $f^0$ is bounded independently of the finite tail length below for sufficiently large $N$. In fact the $P$ variation on a layer is bounded by $2hA$, and $\nabla_Q f^0=H^0-Ae_T$ is bounded by the interval rule, so the mean-zero normalization controls each layer constant.

## 2. The three distributions

Take a fixed large integer $R\ge3$. For the sites $-Q,0,Q$ respectively let $U_j,V_j,W_j$ be the fractions of mass at offsets **strictly less** than $j$ in $P$ steps. Use
$$
 \begin{array}{ll}
 U_0=4/5,\quad U_{-1}=1/5,\qquad
     U_{j-1}=U_j^2/16&(-R<j\le-1),\\
 U_j=0 &(j<-R),\\
 V_j=2U_{j-1},\qquad W_j=2V_{j-1}&(j<0),\\
 V_0=1/2,\quad W_0=1/5,\qquad
 (U_j,V_j,W_j)=(1-W_{-j},1-V_{-j},1-U_{-j}) &(j>0).
 \end{array}                                                       \tag{2}
$$
These are nondecreasing from zero to one and have mass reflection symmetry. Their step differences times $A$ are the reference masses $x^0$. For $-R\le j\le R$, the four short labels at $iQ+jP$ in order $i=-2,-1,0,1$, divided by $A$, are
$$
      D_{j,i}:\qquad U_j,\quad V_j-U_j,\quad W_j-V_j,\quad 1-W_j .
                                                                    \tag{3}
$$
This follows by summing $x^0_{I+Q}-x^0_I$ from before each transition. At the two internal cuts the initial value is zero, at the last it is $A$. The long labels $Y^0/A$ there are
$$
           U_{j+1},\quad V_{j+1}-U_j,\quad W_{j+1}-V_j,\quad 1-W_j .
                                                                    \tag{4}
$$
All are nonnegative, including the neighboring steps by the same formulas. For negative $j$ the inner differences are $U_j,V_j$ until the transition to $j+1=0$, where $V_0>U_{-1}$ and $W_0>V_{-1}$. The rest follows by reflection of long starts $I\mapsto-I-Z_d$. Outside (3) the short labels are binary $0,A$, except for the two half labels at $C,C-Q$ if present. Their conjugates have positive reference mass. All other long labels are nonnegative by the positive high lengths and the averaging rule. These statements only concern a fixed finite number of steps around distinct limiting cuts. Outside them the ordinary constant labels apply.

The important strict inequality, for **each** $-R\le j\le R$, is
$$
 \begin{aligned}
 \sum_{i=-2}^1 D_{j,i}(1-D_{j,i})
      &=-2\big[U_j^2+V_j^2+W_j^2-U_jV_j-V_jW_j-W_j\big]<0.         \tag{5}
 \end{aligned}
$$
At zero the bracket is $23/100$. For $j<0$ we have $0<U_j\le1/5$, $0\le V_j\le U_j^2/8$, $0\le W_j\le V_j^2/16$ by (2), which gives strict positivity. Positive $j$ follows by reflection. In particular the two outside entries of (3) are in $[0,1]$ and the two inside entries are nonpositive.

## 3. Paying the individual inequalities

For brevity use $D'_{j,i}=D_{j,i}(1-D_{j,i})$. Let $P_j$ be the sum of its positive entries and $N_j$ the sum of the absolute negative entries, so $N_j>P_j>0$. Choose $b_{j,i}$ by multiplying the positive entries by $(P_j+N_j)/(2P_j)$ and the negative ones by $(P_j+N_j)/(2N_j)$, keeping zeros zero. Then
$$
     \sum_i b_{j,i}=0,\qquad b_{j,i}>D'_{j,i}\ \text{if }D'_{j,i}\ne0.
$$
At the conjugate row $jQ+iP$ set
$$
      \nabla_P\psi_{jQ+iP}=\theta'_k A^2 b_{j,i},\qquad
      \theta'_k=NB|\bar J|^2/2 .
$$
Take $\psi$ zero before and after the indicated differences, with $\bar J$ as in CornerScale (6). Distinct rows are disjoint for large grids by irrationality of $z$. The row for $-j$ reflects the row for $j$ with $i\mapsto-1-i$, so $\psi$ is odd. It is supported at $jQ+iP$, $i=-1,0,1$.

At a start satisfying $Y^0_I+Y^0_{\mathcal I I}=0$, we claim
$$
                              \nabla_{Z_d}\psi_I\ge0 .             \tag{6}
$$
A positive value of $\psi$ can hurt only the outgoing edge, a negative value only the incoming edge. For $j\le0$ at $i=-1$ the value is positive and the outgoing conjugate label divided by $A$ is $V_{j+1}-U_j>0$. At $i=1$ the value is negative only if $W_j>0$, in which case the incoming conjugate is $W_j-V_{j-1}>0$. At $i=0$ both the outgoing and incoming conjugates are positive whenever $V_j>0$, since they are $W_{j+1}-V_j$ and $V_j-U_{j-1}$. When $V_j=0$ both last entries $b_{j,0},b_{j,1}$ vanish, so the value at $i=0$ vanishes. The positive rows follow by reflection. The same conclusion holds at the conjugate start. This check is needed even though the sums in (5) are favorable.

## 4. Creating room for a strictly positive increase

We next add a much smaller correction with nearly uniform positive slope between a finite number of downward steps. Choose a sufficiently small $\lambda_0>0$, independently of $R$. On each layer choose a probability array $\nu$ supported on
$$
     jQ-P\quad(-R\le j\le-2),\qquad
     jQ\quad(2\le j\le R).
$$
Require mass reflection symmetry. Every such index has $D'_{j,i}<0$. We can ensure that the mean-zero primitive $w$ on each layer of
$$
                           \nabla_P w=1/N-\nu
$$
has $\|w\|_\infty\le\lambda_0/10$. Indeed the negative $j$ in any layer advance by an irrational rotation in the limit along that layer. Take $R$ large enough for these samples to form a sufficiently fine net for every layer, which persists for all large $N$. Send the uniform mass of each grid point to its nearest sample. The discrepancy on any arc is bounded by the uniform mass within the net radius of the two endpoints. Average this assignment with its mass reflection, retaining the discrepancy bound. The bound controls the oscillation of the primitive and $w$ is odd.

Put
$$
              \phi=\psi+t(w-\lambda_0 f^0)
$$
with $t>0$ small **after** $R$ is fixed. At each start of (6) we have
$$
 \nabla_{Z_d}\phi_I\ \ge\ t(-\lambda_0/5+\lambda_0 A e_Z)
                            \ge t\lambda_0/2
$$
for large $N$, since $Y^0_I=0$, $e_Z=hZ/N-p/g$, $Ae_Z\to1$. Further, at every nonzero entry in (5) the inequality
$$
         \theta'_k A^2 b_{j,i}-t\nu_{jQ+iP}>
                                  \theta'_k A^2 D'_{j,i}           \tag{7}
$$
has a fixed positive margin for large grids. This uses only finitely many strict inequalities. The constants may be very small. No bound uniform in the orbit, or in $R$, is being asserted.

Define
$$
 \begin{split}
 L_I&=\theta'_k(A-2H^0_I)\nabla_Q\phi_I,\qquad
 \bar L_a=\frac1N\sum_{I\text{ on layer }a} L_{\mathcal I I},\\
     \nabla_P p'_I&=(L_{\mathcal I I}-\bar L_a)/N^2
                                  \quad (I\text{ on layer }a).
 \end{split}                                                       \tag{8}
$$
Take mean zero for $p'$ on each layer. It is odd by short-start reflection. For sufficiently small $\lambda_0$ and then sufficiently large $N$ we have $|\bar L_a|\le t/4$ on every layer. Indeed the part from $\psi$ is $O_R(1/N)$ by finite support and the other part is $O(t\lambda_0)$ with a constant independent of $R$. This specifies the smallness needed before choosing $R$. Also
$$
                   \|p'\|_\infty=O(1/N),\qquad
       \|\nabla_Q p'\|_\infty+\|\nabla_{Z_d}p'\|_\infty=O(1/N^2).
$$
For the second bound, $L$ has bounded total $P$ variation. In the $P$ variation of $\nabla_Q p'$ the terms from $L$ cost $O(1/N^2)$ by $\mathcal I Q=P$ and the terms from the means have zero sum **with** the other terms on that layer. In detail, $N(\bar L_{a+1}-\bar L_a)$ is a sum of $P$ differences of $L$ over a subset of the group, hence bounded. This proves the variation estimate. The mean of $\nabla_Q p'$ on each layer is zero.

## 5. Checking the lengths

Take the odd array $f=f^0+\phi/N+p'$ and the displacement $B[J f_I+\bar J f_{\mathcal I I}]$ as in CornerScale. It has zero wall normals and is $O(B)$ in enlarged coordinates, so gives points inside the square. On horizontal edges with zero reference sum the two long corrections together give at least $t\lambda_0/N+O(N^{-2})$ by (6) and §4. The other sums have fixed positive margin because the nonzero fractions in (2) are fixed. Thus the horizontal component alone suffices for (1).

On diagonals the right side of the first inequality in CornerScale (7) with $\Delta=\gamma/N$ is
$$
      \theta'_k G(H^0_{\mathcal I I})+
                 (\gamma+L_{\mathcal I I})/N+O(1/N^2).
$$
At positive reference masses $N d_I x_I$ grows like $N$. At a nonzero entry from (5) without reference mass the needed comparison follows from (7) and $d_I=1+O(1/N)$. Everywhere else without reference mass the first term vanishes, the localized derivative of $\psi$ and the array $\nu$ vanish, and the left side is
$$
           \big[t(1+\lambda_0 hA)+L_{\mathcal I I}-\bar L_a\big]/N
                            +O(1/N^2).
$$
This suffices for $\gamma=t/2$. All other pair distances have a fixed margin. This proves (1). $\square$

Although equidistribution was used to choose a finite set, no numerical assertion about density of any particular finite rotation is needed. The tradeoff is that this argument alone need not provide a usable lower cutoff on the grid size.

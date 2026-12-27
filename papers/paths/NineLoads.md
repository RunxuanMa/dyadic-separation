# A load bound for a chain of four

The application is to the ordinary nine-site level with primitive seed $(1,4)$. This note proves the finite combinatorial part independently. The proof includes a small integer subdivision in [nine_loads.cpp](../../scripts/peak_paths/nine_loads.cpp). No path length is supplied to the program.

## 1. The statement

Take a finite ordered list divided into consecutive nonempty blocks. At each entry take four numbers $u,v,w,x$ in $[0,1]$, each nondecreasing down the list. Require
$$
             v'\ge u,\qquad w'\ge v,\qquad x'\ge w
$$
from the last entry of one block to the first of the next. Put
$$
        f=u^2+v^2+w^2+x^2-uv-vw-wx-x .
$$
In each block select an entry maximizing $f$. We will dominate the positive part of this maximum by the sum of at most two nonnegative weights for that block. The same choice works simultaneously for all blocks. Extra weights at two fictitious exterior blocks are allowed.

Make **two copies** of the weights. For $L$ bins, each weight in each copy can go into one bin or be discarded. Write $M_L$ for the maximum, over these assignments, of the minimum load of any bin. The assignments for different $L$ may be unrelated.

**Lemma 1.** There are weights with
$$
     M_5+\tfrac{123}{100}M_9\le 1,\qquad M_9\le4/9 .             \tag{1}
$$
For these weights the deficit in the first inequality dominates a positive absolute constant times $1-v_*$, where $v_*$ is the largest probability of a single full trajectory defined below (zero if absent). Thus in near equality the middle two selected levels change from zero to one in successive blocks, up to errors linear in the deficit. Only three consecutive blocks can carry substantial weight.

If the three break conditions have errors $-\eta$, add $O(\eta)$ to the domination at every block. Indeed increase the middle level $w$ by $\eta$ capped at one at the selected entries, then enlarge the two outside intervals used below by $2\eta$. Monotonicity gives the same comparisons between selected entries. The weights still satisfy (1).

## 2. From levels to weights

Number by blocks. Write the two selected middle levels as $v_i,w_i$, padded by zeros to the left and ones to the right. We have $w_{i+1}\ge v_i$. For an upper bound replace the first and fourth levels by $v_{i+1},w_{i-1}$. Indeed the maximum of $u(u-v_i)$ on $[0,v_{i+1}]$ is at the right endpoint. The maximum of $x(x-1-w_i)$ on $[w_{i-1},1]$ is at the left endpoint.

Threshold the four new levels at a common uniform random number in $(0,1)$. Their first ones appear at
$$
                      (a-1,a,b,b+1),\qquad b\le a+1 .
$$
The pair $(a,b)$ determines the trajectory. Its coordinates are nondecreasing with the threshold. Call it full if $b=a+1$. A full trajectory has one descent $10$ in each of the three blocks $a-1,a,a+1$, with respective binary strings $1000,1100,1110$. Call the three descent positions $A,C,B$ from left to right. A short trajectory ($b\le a$) has descents $A$ at $a-1$ and $B$ at $b$, possibly together. Write $d$ for the probability of short trajectories.

In a block let $P$ be the probability of any descent and $r$ that of two. Among strings with exactly one descent write $D$ for the sum of pairwise products of the three probabilities grouped by descent position. Use the two weights with **roots**
$$
                   \sqrt{P^2-D},\qquad r .                         \tag{2}
$$
Call these primary and secondary. To check domination, append $0,1$ at the ends of a four-vector and write $D_1$ for the five first differences. Then $f=(\|D_1\|^2-1)/2$. Evaluate by two independent thresholds, replacing the square by a dot product. For binary strings with $m,m'$ descents this expression is at most $\min(m,m')$, by counting matched up and down steps. If there is exactly one descent in each and they are in different positions, the dot product is at most two. This saves at least $D$ after averaging. This proves (2).

Write $z_1\ge z_2\ge\cdots$ for the roots in all blocks including the exterior, padded by zeros. Then
$$
         z_i\le1,\qquad \sum z_i\le3-d .
$$
The square root of each load is at most the sum of the roots assigned to it. Thus $L\sqrt{M_L}\le6$, proving the second bound in (1).

## 3. Restrictions on the first roots

Below $u_i\le z_i\le h_i$ are ordered lower and upper bounds, with $0\le u_i\le h_i\le1$. All indices start at one. We have
$$
           d\ge(u_3+u_4-1)_+,\qquad u_2+u_3+u_4+u_5\le2 .          \tag{3}
$$
For the first assertion, if a secondary occurs in the first four then $u_4\le d$. For four primary roots the extreme blocks are at least three apart. No full trajectory can hit both. For the second assertion choose four among the first five in which no full trajectory can have three descents. For five primary roots omit the chronological median. For four omit one breaking any consecutive triple (there are at most two such triples, and they intersect). With fewer primaries there is nothing to arrange. Short trajectories always have at most two descents, counting both a primary and a secondary at a double descent.

Each individual full probability is at most $m=\min(h_3,1-u_4)$. Its three roots are at least its probability by (2), and one of the first four is outside those three, with root at most the remaining probability. Put
$$
            H(t,m)=(t-m)_+\max(m,t/2).
$$
Among nonnegative masses of total $t$, each at most $m$, the sum of pair products is at least $H(t,m)$. This follows from concentrating in one then a second slot for $m<t\le2m$, and bounding the sum of squares by $mt$ for $t\ge2m$. Full trajectories through a primary have distinct descent positions. Consequently
$$
 P-\sqrt{P^2-D}\ \ge\ \frac{H((P-d)_+,m)}{2P}
                   \ \ge\ \frac{H((u_i-d)_+,m)}{2u_i}
$$
for its rank $i$, with zero used at zero. The quotient is nondecreasing by convexity. For a secondary the last quantity vanishes. The slope of $H(t,m)$ in $t$ is at most $t$ on each piece. Applying this to the first two ranks and using the $d$ in the total budget gives
$$
                  \sum z_i\le3-\sum_{i=1}^2\frac{H(u_i,m)}{2u_i}.   \tag{4}
$$

### 3.1 A five-entry test

Let $S=\sum_{i=1}^9 u_i,\ t=\sum_{i=1}^5 u_i$. Suppose $3-S<u_5$. Then $d\le3-S$ and all five leading entries are primary. Put them in chronological order. The hits of any full trajectory among the five are contained in some consecutive triple in this order. Choose one such triple deterministically, completing the hits to that triple. Write $X,Y,Z$ for the probabilities of the groups $123,234,345$ respectively. They sum to $1-d$, and each is at most $m_0=1-u_4$ by the two omitted positions. The completed primary probabilities from full trajectories and the pair products between their different groups are
$$
 p=(X,X+Y,1-d,Y+Z,Z),\qquad h=(0,XY,XY+XZ+YZ,YZ,0).
$$
Write $r_i'$ for the short probabilities of hitting these blocks, so $r_i'\le d$, $\sum r_i'\le2d$. The actual squared primary at slot $i$ is at most
$$
                       (p_i+r_i')^2-h_i .
$$
Indeed distinct full trajectories actually hitting the slot have different descent positions. Completing hits can only increase this upper bound, since each added probability increases the square by at least the additional pair products.

For the actual assignment of lower bounds $u_{\pi i}$ to the five slots we therefore have
$$
                 u_{\pi i}\le p_i+r_i'-h_i/(1+u_{\pi i}).
$$
At least three of $p_i-h_i/(1+u_{\pi i})$ are at least $\max(X,Z)$, and all are at least $\min(X,Z)$. This follows already using $p_i-h_i$, since the sum of group masses is at most one. Thus the total unused capacity in these five inequalities is at least
$(\max(X,Z)-u_3)_++(\min(X,Z)-u_5)_+$, by ordering the capacities and the lower bounds. Reverse the order if necessary so $X\ge Z$.
Take positive $A\le1/(1+u_1)$ and $A\le B\le A+1/(1+u_2)$. The sum of the five subtractions is at least $A XZ+B Y(X+Z)$ by using the smallest reciprocal on the largest $h_i$. With $s=X+Z$ this proves
$$
 0\ge t-2-s+A XZ+Y(Bs-1)+(X-u_3)_++(Z-u_5)_+.                     \tag{5}
$$
If $Bs\ge1$ drop the term with $Y$. The other terms are minimized over the unit square at $X=u_3,Z=u_5$, by their one-sided slopes. If $Bs<1$, use $Y\le1-s$, $XZ\ge m_0(s-m_0)$ and the two outside slots. Then
$$
 0\ge t-3+A m_0(s-m_0)+Bs(1-s),\qquad
       \max(0,u_4+u_5-2(3-S))\le s<1/B .                           \tag{6}
$$
The right side is concave in $s$. We round the two reciprocal contributions to $B$ down separately, using the same first contribution for $A$, and round the right endpoint of (6) up.

### 3.2 Two large entries

Let $s=(z_1+z_2)/2>\sqrt3/2$ and put
$$
                   \sigma=\tfrac12(1-\sqrt{4s^2-3}).
$$
We claim
$$
                    z_4\le\sigma,\qquad T=\sum_{i>3}z_i^2\le3\sigma^2 .  \tag{7}
$$
If a leading root is secondary, the other must be the primary on the same block. Double descents there exclude hits elsewhere. Their probability is at least $2s-1$, leaving mass at most $2(1-s)\le\sigma$ for other roots, which proves the claim in this case.

Otherwise let $U$ be the joint probability of hitting both primary slots, so $U\ge2s-1$. Among such trajectories only full ones can hit a third slot. At most two full trajectories are possible. Let $r$ be the smaller of their probabilities, using zero if fewer than two. The sum of the two $D$'s is at least $2r(U-r)$. Indeed if both full trajectories occur, the slots are consecutive $i,i+1$, with descent pairs $A,C$ and $C,B$. The joint short trajectory with $b=a$ has pair $A,B$, differing in one position from each. The reverse pair $B,A$ would have $a=i+2,b=i$ and is incompatible by threshold monotonicity with either full trajectory. Thus the two full probabilities $r,R$ contribute $2rR$ and the short probability contributes $(r+R)(U-r-R)$. In particular the argument allows an identical descent at one of the two slots.

By the quadratic mean and the upper bound $1+U$ on the sum of the two primary probabilities,
$$
              2s^2\le1+U^2-2r(U-r)=1+(U-r)^2+r^2 .
$$
Now $U-r\ge U/2>1/3$. If it were at most $1/2$ the last two squares would sum to at most $1/2$. Using $r\le1-(U-r)$ gives $U-r\ge1-\sigma$. Apart from the two primaries and the third primary of the larger full trajectory, the roots have total at most $r+3(1-U)\le3\sigma$ and maximum at most $r+1-U\le\sigma$. This proves (7) after sorting.

When $\epsilon=1-s\le1/20$, we have $\sigma\le2.3\epsilon$ by squaring. Six leading weights from the two copies leave three empty bins among nine, so $M_9\le2T/3$. For five bins, if one has none of the six, $M_5\le2T$. Otherwise at least four have just one and at least two of those singletons weigh at most $z_2^2$, so $M_5\le z_2^2+T$. It follows that
$$
           M_5+1.23M_9\le1-\epsilon/3 .                            \tag{8}
$$
To see the linear stability, suppose the left side is at least $.95$. Since $M_5\le2z_3^2+2T$ by omitting the top four copies, $z_3>.6$. A leading secondary is impossible. Some joint full probability $R$ is at least $z_3-(1-U)>.49$, since the two possible full trajectories add different third slots. At the two joint slots the sum of $D$'s is at least $R(U-R)$ by the same descent comparison (the reverse short, when possible, has both positions different from the full one). Thus $2\epsilon\ge1-U+R(U-R)/2$. This proves the claimed linear control.

## 4. Finite verification of the remaining compact region

Run from the repository root
```sh
c++ -std=c++17 -O3 -Wall -Wextra scripts/peak_paths/nine_loads.cpp -o /tmp/nine
/tmp/nine
```
The output is `80175 nodes, depth 44, leaf counts 6819 31020 2249`. The same counts result with undefined-behavior sanitization. Here are the proof rules, so that the finite part can be replayed without accepting a numerical optimization.

* Enclose the first nine roots by ordered closed intervals in units $1/W$, $W=65536$. Begin with the entire cube. Use (3)–(6) and the resulting total cap. For an upper endpoint $h_i$ one may use the budget remaining for any range $j,\ldots,i$ after subtracting all other lower bounds, divided by $i-j+1$. If the lower bound on $s$ from §3.2 reaches $.95$, use (8). Otherwise use (7) whenever applicable, rounding $\sigma$ up by integer bisection. The first leaf count includes all these exclusions and (8).
* For a suffix after the first $n$ roots let $T_n$ bound the sum of its squares. Start with the lower bounds, zero after index nine. Put the remaining linear budget as early as possible in the suffix, respecting the upper bounds and using $h_9$ repeatedly after index nine. This maximizes every initial partial sum on the suffix, hence bounds the square sum by convexity. Also bound each of the first nine squared weights by $x_i=h_i^2$.
* For $L=5,9$ start with $2T_0/L$. Choose a positive integer $K$ and charge $c_i>0$ to each copy of entry $i\le n$, with $b_0=LK-2\sum c_i>0$. Some bin has charge $b<K$ and tail load at most $2T_n(K-b)/b_0$, since the sum of positive charge deficits is at least $b_0$. Enumerate all possible contents of this bin among the first $n$ (at most two of each). The largest resulting upper bound on its load bounds $M_L$. The code takes nonincreasing charges at most $K$ and $K\le6,3$ respectively. It rounds tail contributions up in squared units. The second leaf count uses these upper bounds $a,b$ with $100a+123b<100$.
* In the last test, if $100M_5+123M_9\ge100$, the twelve prefix weights $100x_i$ for two copies of the first six entries could cover five bins at threshold $100-123b-200T_6$. Test by recursion. The largest remaining weight may be used, in a minimal covering subset containing it. If it covers alone take it alone. Otherwise enumerate subsets with that largest weight for which deleting the smallest would fall short. Minimality loses nothing by dropping superfluous weights or substituting the largest for a member. The third leaf count records failure of this necessary condition.
* At each unresolved box split one interval at an interior grid point, using order to propagate bounds. Both children include their common boundary. Failure to split an unresolved box aborts the computation. The choice of coordinate is immaterial. All bounds are integer comparisons. Products in the five-entry test are bounded by $20W^3$, the splitting score by $10700000W^2$, and charge and covering comparisons by $10^5W^2$, all below $2^{63}$.

Every finite strict leaf has a uniform positive margin. Together with (8) this proves Lemma 1, including stability. $\square$

For a chain of length $m<4$ use the same expression $\sum y_i^2-\sum y_i y_{i+1}-y_m$ for the $m$ levels. A chain of three has roots of total at most two by thresholding after replacing the two outer levels by the next and previous middle levels. For two, the single descent occurs in at most one block for each threshold by the break condition. For one the expression is nonpositive. Thus for a partition of four into strictly shorter chains with separate block lists, the total of the roots is at most two. In that case the left side of (1) is at most $(4/5)^2+1.23(4/9)^2<1$.

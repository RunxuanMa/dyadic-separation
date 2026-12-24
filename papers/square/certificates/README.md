# Paper I · Exact certificate replay

The five checks below use Python 3.8 or newer and its standard library. Run them from the repository root. The option `-S` disables site packages and `-B` prevents bytecode files.

```sh
cd papers/square/certificates
set -e
python3 -B -S check.py
python3 -B -S strip.py
python3 -B -S test.py
python3 -B -S depth.py
python3 -B -S polygon.py
```

Each command must exit with status zero and end in PASS or a message beginning with PASS. [replay.txt](replay.txt) records the full output and elapsed wall times, including interpreter startup, for a clean run on CPython 3.12.16. The recorded run took 4.325319132 seconds. A second run with Python optimization enabled produced identical verifier output. Timings vary by machine.

## Scope of the checks

| Program | Inputs | Claim checked |
| --- | --- | --- |
| check.py | instances.py, proof.json | Terminal packing bands for every $2\le n\le9$, including the strict corner comparison at seven sites |
| strip.py | strip.json, shared routines in check.py | Uniform score comparison on the six-site interval $1/2\le t\le(\sqrt7-1)/3$ |
| test.py | The two preceding verifiers and their data | Rejection of six corrupted certificates, including missing cells, incorrect exclusions, bad multipliers and incomplete parameter coverage |
| depth.py | depth.json | Contact deletion at eleven specified planar configurations, comprising two locks and nine finite depths |
| polygon.py | Rational formulas in the script | 1,295 strict comparisons over side counts 7 through 20 and ordered positive integers $a,b$ with $a+b\le m$ |

The two square estimates use the maximum absolute coordinate difference after a common square symmetry and a matching of distinct sites. Call this distance $d_\infty$. The paper proves the geometric inequalities that convert the finite computations into statements about real configurations.

* For $T_n^2-\delta(X)^2\le10^{-5}$, the terminal estimate is $d_\infty(X,P_n)\le10(T_n^2-\delta(X)^2)$. The seven-site reference matches six sites. The remaining site's contribution to the score is uniquely greatest at the designated corner. All other references match every site.
* For six sites, set $h=\sqrt{t^2-1/4}$. The reference $P(h)$ consists of the four corners and $(1/2,h),(1/2,1-h)$. The estimate is $S(P(h))-S(X)\ge10^{-4}d_\infty(X,P(h))$. The verifier extends its parameter boxes to $h=0.226$ to enclose the exact upper endpoint. Feasibility of the reference is used on the stated spacing interval.

These computations cover the indicated parameter ranges. The earlier whole-interval classifications use additional proofs. The deletion witnesses are local statements, and optimality at the corresponding spacings needs a global comparison. The Python checks are separate from Lean kernel verification.

## Auditing the output

| Cover | Roots | Splits | Spacing exclusions | Score exclusions | Inclusions | Signed tests | Maximum certified $q$ bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Eight terminal bands | 502 | 512 | 954 | 0 | 60 | 172 | 0.072 |
| Six-site interval | 84 | 4,715 | 2,517 | 1,309 | 973 | 120 | 0.907 |

For each cover, the sum of exclusions and inclusions equals the number of roots plus the number of splits. The six-site splits comprise 1,438 parameter cuts and 3,277 coordinate cuts. The five local parameter slabs use the endpoints $0,0.014125,0.02825,0.0565,0.113,0.226$. The output column *permille* rounds the largest residual with its quadratic allowance upwards in thousandths.

The geometric verifiers use integer arithmetic at coordinate scale 60,000,000. A reference pair $(a,b)$ encodes $(a+b\sqrt3)/6$ for a coordinate and $(a+b\sqrt3)/36$ for a squared length. A dual entry consists of a zero-based row index and a nonnegative numerator over 10,000. The depth and polygon checks use exact rational arithmetic.

Roots follow lexicographic order of occupied subsets of a $3\times3$ grid. Each node contracts intervals before using its witness. A split specifies an axis and two closed children that share their midpoint. Axis 12 denotes the parameter in the six-site verifier. An exclamation mark records a spacing exclusion and a minus sign a score exclusion. A *fit* leaf gives one symmetry and distinct box indices for all reference sites. The integer endpoints enclose continua of positions and spacings.

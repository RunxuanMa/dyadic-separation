# Checking the square subdivision proofs

These files certify the finite covers used by Sections 2, 3 and 5 of [Online Resource 1](../OnlineResource1.pdf). The checker takes the compressed trees as untrusted input. It needs no search executable, reference transcript or network connection. The original programs are used only for optional regeneration.

## Run from the repository root

```sh
bash scripts/check_search.sh
bash scripts/check_search.sh --test
bash scripts/check_search.sh --sanitize --test
bash scripts/check_search.sh --regenerate
```

The first command needs Bash, XZ Utils and a C++17 compiler with 128-bit integer support (tested with GCC). The test and export options also need Python 3.10+ with the standard lzma module. The script compiles into a temporary directory. The verification report is [here](../../../verification/search.txt).

To check a single archive without the driver, copy this directory alone and run the following commands from the copy.

```sh
set -o pipefail
g++ -std=c++17 -O3 checker.cpp -o checker
xz -dc trees/nine.bin.xz | ./checker nine
```

| Input | Forests | Roots | Splits | Leaves | Nodes |
|---|---:|---:|---:|---:|---:|
| [six](trees/six.bin.xz) | 6 | 504 | 194,978 | 195,482 | 390,460 |
| [seven](trees/seven.bin.xz) | 5 | 180 | 2,143,455 | 2,143,635 | 4,287,090 |
| [nine](trees/nine.bin.xz) | 1 | 167,960 | 1,818,174 | 1,986,134 | 3,804,308 |
| Total | 12 | 168,644 | 4,156,607 | 4,325,251 | 8,481,858 |

The nine-site file also contains a derivative tree with 14 splits and 15 leaves. All counts above are outputs of traversal. The checker never receives an expected node count.

## Proof format

The command-line argument selects the problem. Integers in the stream are unsigned and little-endian. The coordinate and parameter scale is 300,000,000. The checker supplies the domains, orders of the forests and branch formulas in [six.hpp](six.hpp), [seven.hpp](seven.hpp) and [nine.hpp](nine.hpp). In the two row-II searches the parameter is the inward displacement. Elsewhere it is the spacing.

The nine-site derivative tree precedes its forest. Byte `B` bisects the interval at the lower integer midpoint. Byte `D` requires the derivative inequalities throughout the enlarged product of rectangles. Both children of every internal node are mandatory, lower half first.

Each forest contains exactly as many roots as there are sets of occupied cells. Each root begins with a three-byte mask followed by one preorder tree. Cell bit x + columns × y denotes column x and row y, starting at zero. Read the sites in increasing cell order. Grid sizes are 3 × 3 for six and seven sites and 5 × 4 for nine. Masks can occur in any order within a forest. The checker verifies their range, cardinality, uniqueness and the strict diameter bound. Equalities on grid lines are retained.

| Byte | Meaning |
|---|---|
| 0 through 2n−1 | Bisect coordinate k of site i at the lower integer midpoint, with byte 2i+k and k equal to 0 or 1 |
| `T` | Bisect the parameter at its lower integer midpoint |
| `A` | Read a four-byte strictly interior parameter cut |
| `S` | Prove infeasibility by spacing |
| `L` | Prove that the score upper bound falls strictly below the threshold |
| `N` | Prove containment in a specified neighborhood under one square symmetry and an injective label assignment |
| `X` | Verify a local exclusion hypothesis for the old six-site optimum or the seven-site corner lemma |

[core.hpp](core.hpp) reconstructs both closed children from the contracted parent. A coordinate cut has no stored midpoint. The contract-and-split traversal recomputes every bound, including the lower score from a candidate enclosure. The endpoint runs use spacing alone. The six-site terminal and bridge regions use fixed rectangles. The seven-site packing test allows exactly one omitted site. A complete run consumes the entire stream. The reader rejects a depth above 450 or an input exceeding 32 MiB after decompression.

## Arithmetic and proof obligations

Each spacing sweep processes site pairs in increasing order of the larger index, then the smaller index, then x and y. Up to six sweeps propagate forced coordinate orders. In the convex score test, the checker fixes the outlying endpoint of each coordinate interval as an anchor (upper endpoint at equality). It bounds the four vertex values before applying any cuts. If the edge loss is p, the remaining slack is s and p exceeds s, the verifier discards a width of floor(w(p−s)/p) from the worse edge, keeping the boundary. Repeat for at most five rounds, continuing if some width decreased by at least a quarter in the score test. The late six-site and middle seven-site tests instead use direct pair bounds. These conventions specify the box to which the next cut applies.

Integer Newton iteration checks the defining pair of squared inequalities for every nontrivial square root. The two coordinate differences in a convex cap have magnitude at most 2D, so their sum of squares is at most 8D². Widened products are used for interpolation, threshold comparisons and derivative bounds. The checker uses no floating-point comparisons.

The article proves the feasibility or endpoint extension used for each candidate bound, the local comparison lemmas, and equality on the surviving branches. In particular an X leaf checks the input to an analytic exclusion, and an N leaf checks containment. The program does not infer global uniqueness from a box center. The original fine crossing isolations, the comparison with Hinow and the small finite inequalities outside the searches retain their own checks. The [packing and strip certificates](../certificates) are separate.

## Reproduction and adversarial tests

[export.py](export.py) instruments temporary copies of the three original sources, records the decisions of their integer searches without initial symmetry reduction and checks their original transcripts. The regeneration option compares uncompressed bytes, so differences between XZ encoders are immaterial. For a custom destination use `python3 export.py six /tmp/proofs --xz` from this directory.

[test.py](test.py) exchanges complete roots and checks that the valid reordered proof passes. It also requires a clean rejection for 15 mutations, including duplicate masks, missing children, a false neighborhood, a false derivative bound and trailing bytes. A crash or an unrelated error fails the test.

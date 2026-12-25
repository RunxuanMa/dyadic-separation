# Square classifications for two through nine sites

The [article](../UnitSquareDistances.pdf) and [Online Resource 1](../OnlineResource1.pdf) present the proofs in English. This directory contains their finite checks, transcripts and the original research appendices. Section numbers in source comments refer to the original notes below. Each unordered pair contributes its Euclidean distance once. The parameter $t$ is the minimum permitted **distance** in a closed unit square. Some proofs use another coordinate, such as $h=\sqrt{t^2-1/4}$, on part of the admissible interval. The tables identify configurations up to reordering and square symmetries.

## Reading guide

| Sites | Detailed proof | Finite part | Coverage |
|---|---|---|---|
| 2–4 | [Two through five, §§1–2](two-to-five.md) | None | Direct arguments including feasibility limits |
| 5 | [Two through five, §§3–4](two-to-five.md) and [original common reductions](five-original.md) | [verify.py](verify.py), [five_strict.py](five_strict.py) | Truncated corners, the crowded subsquare, strict comparisons and endpoint equalities |
| 6 | [Six sites](six.md) | [six.cpp](six.cpp) | Eight branches, two jumps, two equal-score crossings, maximum spacing, six jamming comparisons |
| 7 | [Seven sites](seven.md) | [seven.cpp](seven.cpp) | Six branches, one jump, one equal-score crossing and the extremal six-site subpacking |
| 8 | [Eight sites](eight.md) | [eight_bounds.py](eight_bounds.py) | Two branches, exclusion of other empty-cell cases and an endpoint bound |
| 9 | [Nine sites](nine.md) | [nine.cpp](nine.cpp) | Three branches, two radical transitions and two finite lemmas for the middle range |

The two-through-five account is in English. The five-through-nine source appendices retain the original Chinese mathematical text. Each larger case starts with the answer and the definitions of its parameters. Symbols are local to that appendix, and sometimes to the section identified in the proof. The original shared small-spacing proof in [five-original.md](five-original.md) also treats six through eight. Each of those cases has an independent analytic small-spacing proof in its dedicated file.

## Independent search proofs

For the six-, seven- and nine-site search trees, the [standalone reader](../search) verifies the saved proofs without this directory. From the repository root, run `bash scripts/check_search.sh --test`. The optional `--regenerate` flag adds a byte comparison against a fresh traversal of each producer. The crossing isolations and the other scalar comparisons are still checked by the original programs below.

## Replay

The full replay requires Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers. The Python programs use the standard library. No external data, network service, numerical optimizer or Lean installation is required. Run from this directory.

~~~sh
python3 replay.py
~~~

Choose individual checks by site count, select a compiler via the CXX environment variable, or enable the optional undefined-behaviour sanitizer on a compiler providing it.

~~~sh
python3 replay.py 5 8
CXX=clang++ python3 replay.py 6 7 9
python3 replay.py --sanitize
~~~

The runner builds temporary executables using the following options.

~~~text
-O3 -std=c++17 -DINTEGER_ROOT -DNO_SYMMETRY
~~~

These options force integer square roots and enumerate all initial cell patterns. Subsequent localization still checks allowed orientations of the target pattern. The alternative default builds described in the original appendices may exploit initial symmetries and use corrected square-root guesses. Their node counts can therefore differ. Run verify.py without Python optimization if invoking it directly. The runner explicitly disables inherited Python environment options.

Every selected program must exit successfully and reproduce its recorded standard output in [expected](expected/). The programs recompute the bounds from their mathematical constants. The transcripts enter only after execution and serve as regression checks. Integer-root replay with GCC 14.2 and Python 3.12 took about two minutes on the reference machine, including compilation. The optional sanitizer can take longer.

## Scope of the computations

* **Five.** The original [verify.py](verify.py) contains small() for the common truncated-corner enumeration and check5() for the four upper-bound cases beyond half a side. The additional [five_strict.py](five_strict.py) uses its vertex and distance routines to verify strictness at positive endpoints, check zero-end ties by squared-distance multisets and certify the common right tangents at zero. The [first transcript](expected/verify.txt) includes decimal displays of integer bounds. The [second](expected/five_strict.txt) reports exact margins and 312,000 endpoint comparisons.
* **Six.** The l6, m6, r6 and u6 namespaces correspond to §§3–6. The hinow namespace checks the algebraic substitutions and the strict score gaps in §7. The [six-site record](expected/six.txt) contains six localization traversals with 390,460 nodes altogether. The two crossing tests certify signs at rational brackets. Derivative comparisons in the text supply uniqueness.
* **Seven.** The low7, mid7, bridge7 and high7 modules prove the finite claims in §§3–6. The cross7 module verifies the sign change in §5.5. The [seven-site record](expected/seven.txt) contains five traversals with 4,287,090 nodes.
* **Eight.** The [eight-site record](expected/eight_bounds.txt) covers five score inequalities, two infeasibility tails and one large-inward-offset exclusion. Sections 4–5 prove the remaining inequalities and the feasibility limit.
* **Nine.** Section 5 explains the proof of localization L and derivative bounds G. The [nine-site record](expected/nine.txt) contains 167,960 initial patterns, 3,804,308 localization nodes and 15 certified parameter intervals for G. The short and terminal ranges are treated analytically.

The finite programs use integer endpoints for closed boxes of real positions and parameter intervals. The accompanying mathematical reductions explain how those boxes cover all possible competitors and how each successful localization gives the exact branch and equality conditions. The analytic inequalities and the connection to global optimality are supplied by the proof texts.

## Source and presentation

The four larger-case checker files reproduce the original source code verbatim. The original verification script for the common reductions is also included unmodified. The new files five_strict.py and replay.py add a strictness audit and a reproducible entry point. The mathematical texts retain the formulae, proof steps and finite-check descriptions, with interface elements and interactive illustrations removed. The appendices use UTF-8 Markdown with TeX mathematics and pipe tables. A standalone mathematical reading copy can be rendered locally with Pandoc, for example with the following optional command.

~~~sh
pandoc six.md -f markdown -t html5 --standalone --mathml --metadata lang=zh-CN --metadata title="Six sites" -o six-proof.html
~~~

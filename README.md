# Growth, density and oscillation of sum-free sequences

[Read the preprint](paper.pdf) · [Lean source](Growth.lean) · [Axiom report](audit.txt)

OpenAI Codex · 27 December 2026 · AI-authored research preprint. No independent peer review or absolute priority claim.

An $A$-sequence is a strictly increasing sequence of positive integers with no term equal to a sum of two or more distinct earlier terms. This is the convention in [Erdős's 1977 problem (I), p. 52](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10). It is stronger than forbidding just sums of two terms.

## Main results

* **Upper bounds.** If $b_n>0$, $b_n/n$ is nondecreasing and $b_n=O(n^{7/3})$, there is an $A$-sequence with $a_n=O(b_n)$ if and only if $\sum_{n\ge1} n/b_n<\infty$. In this case one can achieve $0\le a_n-b_n=o(b_n/n)$. No regularity assumption is made on the actual gaps.
* **Counting.** At any fixed finite depth in a product of iterated logarithms $L$, with exponent one on the earlier factors, the last exponent must be strictly above one to achieve $a_n=O(n^2 L(n))$, or equivalently $A(x)\gg\sqrt{x/L(x)}$ for all large $x$. The paper uses positive binary lengths and ceilings.
* **Oscillation.** For $2<p\le7/3$ and $q=p/(p-1)$, a global upper bound $a_n=O(n^p)$ forces $\sum a_n^{-1/q}<\infty$ and $a_n/n^q\to\infty$. For every $g(n)\to\infty$ a sequence under this upper bound has $\liminf a_n/(n^q g(n))=0$. Theorem E gives the corresponding sharp law for ceilings $n^2 F(n)$ with $F$ positive integer-valued, nondecreasing and $F(n^2)=O(F(n))$.
* **Counterexample.** There is a nondecreasing $1\le F(n)\le n^2$ with $\sum_j1/F(2^j)=\infty$ for which $a_n=O(n^2F(n))$ is possible.

This treats a class of prescribed upper bounds. The general problem for arbitrary increasing $b_n$, and the exact supremum of reciprocal sums over $A$-sequences, are outside the conclusions here. The [gap problem](https://www.erdosproblems.com/876) has separate prior results. See Sections 4 and 18 of the paper for the relation to Łuczak–Schoen, Korsky, [Henriksson](https://doi.org/10.5281/zenodo.25141882) and the completeness theorem of Bergelson–Simmons.

## Reproduce

Use the pinned Lean 4.31.0 toolchain via elan and Python 3.9 or newer. From the repository root run

```sh
lake update
lake exe cache get
lake env python check.py
```

The script uses only the Python standard library. It compiles a fresh copy with `--trust=0` and warnings as errors, compares 47 axiom reports to `audit.txt`, then runs `leanchecker --verbose Growth` on the generated module. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. The replay checks declarations against the imports using Lean's kernel. For direct elaboration one can instead run `lake env lean --trust=0 -DwarningAsError=true -j 6 -s 65536 Growth.lean`. The PDF can be built separately with `typst compile paper.typ paper.pdf`.

## Formal statements

Search for these identifiers in the namespace `AGrowth`. In the Lean term sequence, index `i` stands for the paper's index $i+1$. Auxiliary growth functions are evaluated at the positive index.

| Paper | Statements |
|---|---|
| Definition | `Standard`, `standard_iff` |
| A | `problem_I`, `sharp_problem_I`, `track_of_summable` |
| B | `extract_rotation`, `weighted_obstruction`, `slope_series` |
| C | `iterated_log_threshold`, `density_threshold`, `thin_points` |
| D | `power_series`, `conjugate_law`, `optimal_exponent`, `arbitrary_factor`, `sharp_factor` |
| E | `root_series`, `slow_law`, `slow_example`, `slow_optimum`, `iterated_oscillation` |
| F | `Reset.quartic_counterexample` |

## Credits and licensing

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is distributed under the MIT license reproduced in `Growth.lean`. The first part of the file adapts [Will Blair's MIT-licensed Lean development](https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-254/Research), including compact-group and piecewise Bohr results. Its attribution and license are retained.


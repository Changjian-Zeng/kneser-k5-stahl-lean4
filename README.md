# Weighted multicoloring of five-uniform Kneser graphs

Changjian Zeng · [ORCID 0009-0002-4480-3801](https://orcid.org/0009-0002-4480-3801)

This Lean 4 project proves four residue classes and a finite equivalence for the remaining one. **The full five-uniform conjecture is open in this project.** Import `K5` for all the declarations below.

## Results

The vertices are five-element subsets of `Fin n`. Disjoint vertices receive disjoint palettes. For nonnegative integral point weights $w$ put $D=\sum_i w_i$ and $d(A)=s+\sum_{i\in A}w_i$. The predicate `K5.Exact d t` includes attainment at $t$ and the lower bound against every coloring. A surplus of colors can always be trimmed.

| Declaration in `K5` | Statement for $n\ge 10$ |
|---|---|
| `weighted_defects` | For $Q\ge1$ and $0\le j\le3$, demand with $s=5Q-j$ has optimum $D+Qn-2j$. |
| `weighted_four_residues` | For $s=5q+r$, $2\le r\le5$, the optimum is $D+nq+n-10+2r$. |
| `through_twelve` | For $10\le n\le12$ the same formula holds for $1\le r\le5$. |
| `kg12_5_66_eq_160` | The 66-fold chromatic number at order 12 is 160. |
| `support_four_weighted` | For $1\le s\le5$ and at most four positive weights of any size, the optimum is $D+n-10+2s$. |
| `full_iff_last` | The full weighted formula is equivalent to the uniform family $\chi_{5Q-4}=Qn-8$, $Q\ge1$. |
| `last_iff_46` | This last family is equivalent to $\chi_{46}=10n-8$ at the 35 orders $13\le n\le47$. |
| `forty_one_and_spikes` | Equivalently one needs the 35 tests $\chi_{41}=9n-8$ and, at each order from 15 through 23, optimum $n+5$ for base 1 with nonzero weights $(9,1,1,1,1)$. |
| `row_equivalence` | The row-dependent tests in `RowTests` suffice. |
| `visibility_iff`, `visibility_three` | The local four-point deletion criterion `Visibility j` is equivalent to `SupportFormula (j+1)`. In particular `Visibility 3` holds. |
| `last_iff_visibility_twelve` | The remaining residue is equivalent to `Visibility 12`. |
| `Tight.replacement` | On two overlapping nine-point grounds, equality in the local palette bound permits removal of the weight on their central five-set. |

The equivalences leave their test instances undecided. The four-support assertion concerns the support of the point weights in the displayed demand. Arbitrary complete fivefold layers cannot be appended to its lower bound without an additional argument.

## Boundary of the 41-fold reduction

`K5.forty_one_of_covers` has the explicit argument `h : K5.CoverChecks`. It formalizes the implication from three finite covering statements to the 41-fold equivalence. The three statements, defined in `K5/Paired.lean`, require avoiding fewer than 10, 8 and 7 marked rows respectively. The middle template has 39 requests. The obstruction for those requests, `K5.request_obstruction`, has its own proved certificate checker.

`K5.Template.reduction` fixes the concrete combinations of paired points, proves the sizes and transitivity properties in Lean and reduces the premises to the three fixed-size cases in `K5/Checks.lean`. No proof of `CoverChecks` is supplied here. The supplementary Python checks are independent computations. No Lean proof calls them or imports their results. Neither `last_iff_46` nor `forty_one_and_spikes` depends on the three hypotheses.

## Verification

The toolchain is Lean 4.36.0. The manifest pins Mathlib and its dependencies. From a clean checkout on a Linux verification host with the toolchain installed, run

```sh
lake exe cache get
lake build
python3 -B scripts/audit.py
python3 -B scripts/inspect_modules.py
lake env python3 -B scripts/replay.py
```

The first audit scans source with nested comments removed, restates central claims directly using subsets and palettes, and checks selected axiom reports. The second inspects the constants of every project module imported by `K5`. Both allow only `propext`, `Classical.choice` and `Quot.sound`. The replay script records the invocation, exit code and matching output line from the toolchain's `leanchecker` for each module. It uses ordinary replay for the 142 submodules and `--fresh` for the root import `K5`. Mathematical interpretation still requires review of the definitions and statements.

The general Schrijver lower bound uses integer cubical and Newton arguments. The separate support proofs use real finite-dimensional arguments including compactness. The software adapts foundational definitions, coloring constructions and the discrete Schrijver development from the author's [four-uniform formalization](https://github.com/Changjian-Zeng/kneser-k4-stahl-lean4). The five-uniform project builds independently.

## Disclosure

Large language models assisted with mathematical derivations, writing and Lean 4 formalization. The human author takes full responsibility for mathematical correctness and all verification.

Licensed under Apache-2.0.

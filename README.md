# Multicolorings of 5-uniform Kneser graphs in Lean 4

Changjian Zeng · [ORCID 0009-0002-4480-3801](https://orcid.org/0009-0002-4480-3801) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)

[![Lean 4 CI](https://github.com/Changjian-Zeng/kneser-k5-stahl-lean4/actions/workflows/lean_ci.yml/badge.svg?branch=main)](https://github.com/Changjian-Zeng/kneser-k5-stahl-lean4/actions/workflows/lean_ci.yml)
[![Paper DOI 10.5281/zenodo.25734438](https://img.shields.io/badge/Paper_DOI-10.5281%2Fzenodo.25734438-0077B6)](https://doi.org/10.5281/zenodo.25734438)
[![Software DOI 10.5281/zenodo.25734408](https://img.shields.io/badge/Software_DOI-10.5281%2Fzenodo.25734408-087F68)](https://doi.org/10.5281/zenodo.25734408)

**Four residue classes are proved for every $n\ge10$.** For $q\ge1$ and $0\le r\le3$, the [constant-multiplicity theorem](K5/Main.lean#L78) gives

$$
\chi_{5q-r}(\mathrm{KG}(n,5))=qn-2r.
$$

For $10\le n\le12$, [all five classes are proved](K5/Resolved.lean#L29). In particular, [the 66-fold chromatic number of $\mathrm{KG}(12,5)$ is 160](K5/Resolved.lean#L43).

**The remaining family is open in this project.** Proving $\chi_{5q-4}(\mathrm{KG}(n,5))=qn-8$ for every $q\ge1$ and $n\ge10$ is equivalent to proving 35 equalities at a single multiplicity.

$$
\chi_{46}(\mathrm{KG}(n,5))=10n-8 \qquad (13\le n\le47).
$$

Lean proves [the equivalence](K5/Finite.lean#L72). The [table of 35 tests](TARGETS.csv) lists the values required by this reduction. The status `open` means that this formalization does not decide the corresponding equality.

[Weighted theorem](K5/Main.lean#L62) · [Four-point support](K5/Support.lean#L47) · [The 41-fold criterion](#the-41-fold-criterion) · [Verification](#verification)

## Additive point weights

The vertices of $\mathrm{KG}(n,5)$ are five-element subsets of an $n$-point set. Each vertex receives a palette of distinct colors. Disjoint vertices must receive disjoint palettes. Write $\chi_s$ for the minimum total number of colors when every vertex requires $s$ colors.

Give each ground point a nonnegative integer weight $w_i$. Write $D=\sum_i w_i$ and let vertex $A$ require $d_{s,w}(A)=s+\sum_{i\in A}w_i$ colors. For the four proved residue classes, and for all five classes when $10\le n\le12$, these weights increase the optimum by exactly $D$.

The [support theorem](K5/Support.lean#L47) also gives the optimum $D+n-10+2s$ for $1\le s\le5$ whenever at most four points have positive weight. Their weights may be arbitrarily large. This support result alone does not cover bases $6,11,16,\ldots$.

## The 41-fold criterion

[The full weighted formula](K5/Finite.lean#L69) is equivalent to the remaining unweighted family. There are two ways to use multiplicity 41.

- **Without extra hypotheses**, [the equivalent test suite](K5/Residual.lean#L69) consists of $\chi_{41}=9n-8$ for $13\le n\le47$ **together with nine weighted cases**. For each $15\le n\le23$, take base 1 with nonzero weights $(9,1,1,1,1)$. The required optimum is $n+5$.
- **With three covering hypotheses**, [the 41-fold tests alone suffice](K5/Checks.lean#L38). These hypotheses remain unproved in this Lean project. The [supplementary Python searches and logs](cover_checks/README.md) provide computational evidence for them. No Lean proof uses the output of those computations.

The middle covering problem involves 39 requests. The [local obstruction for those requests](K5/Request.lean#L95) has a Lean proof. The [covering premise](K5/Checks.lean#L13) is a separate statement. In [the table](TARGETS.csv), `row_fold` and `row_target` describe the unconditional [order-dependent tests](K5/Residual.lean#L85). The final pair of numerical columns uses the three covering hypotheses.

<details>
<summary>Lean declarations and source locations</summary>

Import `K5`. The predicate `K5.Exact d t` includes both attainment and a lower bound against every coloring.

| Declaration in `K5` | Result |
|---|---|
| [`constant_defects`](K5/Main.lean#L78) and [`weighted_defects`](K5/Main.lean#L62) | Four residue classes with constant or additive demand |
| [`weighted_four_residues`](K5/Main.lean#L57) | Equivalent parameterization with remainders 2 through 5 |
| [`through_twelve`](K5/Resolved.lean#L29) and [`kg12_5_66_eq_160`](K5/Resolved.lean#L43) | All multiplicities through twelve points |
| [`support_four_weighted`](K5/Support.lean#L47) | At most four points of positive weight, bases 1 through 5 |
| [`full_iff_last`](K5/Finite.lean#L69) and [`last_iff_46`](K5/Finite.lean#L72) | The remaining family and the 35 tests |
| [`forty_one_and_spikes`](K5/Residual.lean#L69) | 41-fold tests plus nine weighted instances |
| [`forty_one_of_covers`](K5/Paired.lean#L55) and [`Template.reduction`](K5/Checks.lean#L38) | Conditional 41-fold equivalence |
| [`row_equivalence`](K5/Residual.lean#L85) | Equivalent tests with order-dependent multiplicities |
| [`visibility_iff`](K5/Visibility.lean#L245) and [`visibility_three`](K5/Visibility.lean#L248) | Local deletion criterion and four-point support |
| [`last_iff_visibility_twelve`](K5/Visibility.lean#L303) | Equivalence with `Visibility 12` |
| [`Tight.replacement`](K5/Tight.lean#L122) | Replacement of a weight on overlapping nine-point grounds |

</details>

## Verification

The project builds independently with Lean 4.36.0 and the [pinned dependencies](lake-manifest.json). From a clean checkout on Linux, run

~~~sh
lake exe cache get
lake build
python3 -B scripts/audit.py
python3 -B scripts/inspect_modules.py
lake env python3 -B scripts/replay.py
~~~

The [workflow](.github/workflows/lean_ci.yml) checks the source, restates central claims using subsets and palettes, requests 78 named axiom reports, inspects all 143 project modules and replays the root import with `--fresh`. The two audits allow only `propext`, `Classical.choice` and `Quot.sound`. The final command above also replays each of the 142 submodules separately.

The general Schrijver bound uses integer cubical and Newton arguments. The separate support proofs use real finite-dimensional arguments including compactness. The project adapts foundational definitions, coloring constructions and the discrete Schrijver development from the author’s [four-uniform formalization](https://github.com/Changjian-Zeng/kneser-k4-stahl-lean4).

## Disclosure

Large language models assisted with mathematical derivations, writing and Lean 4 formalization. The human author takes full responsibility for mathematical correctness and all verification.

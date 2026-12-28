# Reproduction of the three covering searches

[`K5/Checks.lean`](../K5/Checks.lean#L38) defines the three finite statements below. The code in this directory supplies separate computational evidence. No Lean theorem reads the logs, runs the searches or assumes their correctness as an axiom.

| Lean premise | Rows | Columns | Marks allowed | Orbits of two rows | Calls in first check | Calls in second check |
|---|---:|---:|---:|---:|---:|---:|
| `Template.avoid 12 9` | 192 | 3,840 | 9 | 10 | 1,950,709 | 1,429,678 |
| `Template.avoidMarked` | 192 | 3,840 | 7 | 40 | 17,612 | 18,793 |
| `Template.avoid 13 6` | 432 | 23,040 | 6 | 30 | 16,196 | 16,196 |

Each search completed without finding a cover. The scripts in `alternate` construct incidences separately. Some traverse the same search tree in a different order. The two implementations share the same mathematical pruning principles.

## Running the computations

Use Python 3.10 or newer with assertions enabled. Run the following from this directory.

```text
python -B ordinary.py
python -B paired.py
python -B alternate/circles.py
python -B alternate/trans.py 7
python -B alternate/onerun.py 6
```

The corresponding output files have the same stem and suffix `.log`. The first two commands form one check and the last three the second. A failed assertion or a reported cover invalidates the check.

## What is enumerated

The rows are five-sets choosing at most one point from each pair $(0,1),(2,3),\ldots,(10,11)$ and, on thirteen points, possibly the unmatched point 12. The Lean definitions use the map $i\mapsto\lfloor i/2\rfloor$. A column is obtained from a circular permutation of the blocks and orientations of the pairs. Its marks are the images of the cyclically stable sets. The weighted case also marks the three images of
$\{0,2,4,9,11\}$, $\{0,2,7,9,11\}$ and $\{0,5,7,9,11\}$.
Here the first two positions are fixed to 0 and 1 in that order. The resulting 39 sets are precisely `K5.V0`. The additional 7,216-node check in `paired.py` concerns this local obstruction, which also has a separate Lean proof.

For the ordinary case on twelve points, fix pair zero first and choose one orientation of the circular block order up to reversal. For thirteen points put the singleton last and use one representative of each reversal pair. In `paired.py` the first block label is larger than the last, while in `alternate/single.py` it is smaller. Reversing the block order and flipping each pair reverses the circle about the singleton and preserves the stable sets. The two conventions produce the same columns. An uncovered column supplies a permutation witnessing the desired statement.

## Why the search prunes

If a cover of the prescribed size exists, choose two of its rows with maximum overlap $M$ in columns. The permutations of ordinary blocks and the exchanges of their endpoints preserve the incidence problem. In the ordinary twelve-point case the first row can be fixed. The second row is classified by whether the omissions agree and by Hamming distance on shared blocks. In the other two cases the two rows are classified jointly by their incidences on the distinguished points and the multiset of joint patterns on the other pairs. The search treats all representatives and excludes any further row whose overlap with a chosen row exceeds $M$.

With $s$ slots left, a completion cannot cover more remaining columns than the sum of the largest $s$ gains. The analogous bound after reserving one slot removes individual candidates. Branch on a still uncovered column. Each completion has a first retained row meeting that column. Excluding earlier siblings therefore loses no completion. The Lean reductions justify padding a smaller set of marked rows to the specified size and transporting the weighted template to any distinguished point.

The exact three hypotheses, including the direction of each inequality and the permutation convention, appear in `K5.Template.reduction`. Turning the search into kernel-checked proof terms remains open in this package.

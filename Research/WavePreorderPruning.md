# Single-traversal pruning with interchangeable witnesses

## Prune on witnesses directly

Some dynamic programs attach different choices to the same
observable price. Use a decidable reflexive, transitive relation
on records. No antisymmetry is required. In [PreorderPruning](../RCompress/Algorithms/Waves/PreorderPruning.lean), insertion
compares the new witness x with a current survivor y.

* If y covers x, retain the remaining list and stop.
* If x covers y, discard y and continue.
* If they are incomparable, keep y and continue with the tail.

An early discard remains justified even if x is itself covered
later, by transitivity. Incomparability between a retained y
and the recursive output follows from its previous separation,
the failed comparisons and the subset property. `insert` proves
these invariants. `prune_ok` composes them with a potentially
much larger specification represented by the input pool. This
is useful when several prefixes encode indistinguishable costs
but the chosen actions must remain executable.

## Comparison cost and evidence

The executable counter charges one directional test when
the first comparison succeeds and otherwise two before recursion.
`work` bounds a pool of n by n(n−1). `sharp` attains that
bound on pairwise incomparable input. Constructing the counter
as a separate recursive function recomputes some intermediate
lists, so its evaluation time is outside the charged model.

[WKeepStudy](../WKeepStudy.lean) uses six patterns and nineteen pool sizes. The order
ignores a distinct witness identifier. There are 22,220
directional tests against 106,584 available under the bound.
On 96 incomparable candidates all 9,120 tests are needed.
With 96 tied prices only 95 are needed. Compare the survivors
to a separate full pairwise dominance test using `lake exe WKeepStudy | cmp - Research/Data/WKeep.csv` for
[WKeep](Data/WKeep.csv). The insertion order chooses representatives on ties.
Do not infer a hardware ranking from these counts.

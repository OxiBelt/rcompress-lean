# Direct access to a price record

## Select without scanning

Let j denote the [strict-prefix endpoint](WaveQuotientRanks.md).
The fee of the i-th record, counting from one, is F(i) for i ≤ j
and F(j)−(i−j) otherwise. Call this value B. The first index with
that fee is exactly ⌈N/B⌉.

[QuotientIndex](../RCompress/Algorithms/Waves/QuotientIndex.lean) proves `value` on rank outputs, including ties. `first`
identifies strict records by inverting their own fee. `witness`
shows no index in the requested range is skipped, which makes
`lookup` total on that range. The stronger `table` equality
preserves list order. Request only 1 ≤ i ≤ rank(K), where K is
the maximum period count available. The Lean arithmetic function
is total outside the contract and its out-of-range outputs carry
no interpretation.

Precompute the pivot and pivot fee once, then perform a constant
number of integer operations per selected index. The list version
visits exactly rank(K) output positions. The mathematical operation
count assumes shared constants and unit-cost arithmetic. The Lean
definitions recalculate pure subexpressions and the study makes
no elapsed-time inference.

## Evidence

[WPickStudy](../WPickStudy.lean) checks seven floors and seven limits on each of 72 masses.
A dense scan visits 3,610,516 positions. Direct generation yields
the identical 40,748 output pairs. For larger arithmetic tests,
set s to powers of two through 2¹²⁸ and N=s(s+2). The study samples
nine ranks per curve, including both sides of the transition and
the final pair, with no allocation proportional to N. Reproduce
[WPick](Data/WPick.csv) with `lake exe WPickStudy | cmp - Research/Data/WPick.csv`.

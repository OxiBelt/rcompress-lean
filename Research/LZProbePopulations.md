# Transfer transition counts to direct addresses

Distinct addresses are injective and their filtered edge lists
are sublists of the canonical keys. Both lists have length 2^n.
A missing sublist would give 2^n+1 distinct sublists inside a
collection of length 2^n. [ProbePopulations](../RCompress/Algorithms/Waves/ProbePopulations.lean) derives the permutation and then
transfers the [link count](LZProbeCellCount.md) by induction over
permutations.

[JPopStudy](../JPopStudy.lean) reconstructs addresses from their individual powers of two
and compares the entire collection with independently sorted
sublist addresses. It records the sum of the largest adjacent
pair of answer layers separately from grid entries. Reproduce
[JPop](Data/JPop.csv) with `lake exe JPopStudy | cmp - Research/Data/JPop.csv`.

These are cell populations. Rolling tabulation also retains a
list of state keys in the current implementation. Payload widths,
order lists and the cost of maintaining alternate layer indexes
must be accounted for separately when choosing a layout.

# Certify the support cutoff at every suffix

Choose one penalty, 15N+1, at block entry. Do not shrink it as
the parser walks backward. A suffix of output length k ≤ N has
supported charge at most 15k. One missing symbol suffices to cross
the common threshold. The proof in [LearnedThreshold](../RCompress/Formats/Deflate/Learned/LearnedThreshold.lean) derives k ≤ N from the
graph and the requirement that the position follow the dictionary.
It identifies the accumulated bits using the uniqueness of additive
encoding. The general [table certificate](LZGatedTable.md) applies
without inspecting an individual winning tie.

[JBoundedStudy](../JBoundedStudy.lean) compares incoming lists directly before pruning on a constant
source, an alternating source and two mixed sources, each with four
bytes of history. It computes the number of preference tests with
the same short-circuit rule as the solver. Reproduce [JBounded](Data/JBounded.csv) with
`lake exe JBoundedStudy | cmp - Research/Data/JBounded.csv`. Empty alphabets can yield the largest apparent savings while
producing no result. Inspect the individual rows before choosing a
strategy for a workload.

A bounded implementation needs the input length only for the late
reference. Early support can use the [local predicate](DeflateLearnedLocal.md).
Total time can still increase if its lookup dominates the removed
work. The proof supplies no hardware latency weights.

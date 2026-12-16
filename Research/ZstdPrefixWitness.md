# Every permitted triple has a legal witness

## A constructive converse

Given i, l, c and p satisfying the [closed-prefix constraints](ZstdPrefixShape.md),
start with l−p literal zeros. If c>0 this is positive.
Emit a distance-one copy of length i−l−3(c−1), then c−1
copies of length three at the same distance. End with p
literal zeros. For c=0 simply emit all i literals.

[PrefixWitness](../RCompress/Formats/Zstd/Joint/PrefixWitness.lean) proves every overlap against the declarative copy
equations, validates the copy bounds and composes the
stream while preserving its history. The resulting
expansion yields exactly i zeros with the requested
counters. Conversely every such expansion satisfies the
constraints. Existence over all input strings is therefore
already witnessed by a single zero source at each length.

## Reproduction

[ZZeroStudy](../ZZeroStudy.lean) decodes all witnesses at ten small lengths for
2,611 cases total. At the 131,072-byte limit it separately
checks count and length on a 131,071-byte copy, a run of
43,690 minimal copies with two literals and an all-literal
stream. Reproduce [ZZero](Data/ZZero.csv) with `lake exe ZZeroStudy | cmp - Research/Data/ZZero.csv`. The full-limit
statements about expansion are formal consequences of
the theorem, not measured scalar replay of the long runs.

Construction takes linear token work, with one arithmetic
formula for the variable-length copy. It is an existence
and debugging oracle. A particular input, depth restriction
or history allowance can still remove feasible triples.

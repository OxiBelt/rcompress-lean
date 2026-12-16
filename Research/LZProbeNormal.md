# Prove that two forms suffice for deterministic gates

Use the [finite coverage theorem](LZProbeCoverage.md) first.
Its representative never repeats a key. A blank trace omitting
the header must cover every fee, hence its order is a permutation
of the edge list. Apply [path inclusion](LZProbeInclusion.md)
to that representative and compose the two subset relations.

[ProbeNormal](../RCompress/Algorithms/Waves/ProbeNormal.lean) separates the data describing the strategy from the
decision tree it denotes. One form checks occupancy first and
the others specify permutations. The result is existential over
all deterministic competitors. A solver can therefore generate
these forms directly without ever expanding the full tree library.

[JNormalStudy](../JNormalStudy.lean) classifies every tree through three edges and counts
distinct representations and strict reductions. Reproduce
[JNormal](Data/JNormal.csv) with `lake exe JNormalStudy | cmp - Research/Data/JNormal.csv`. With zero edges the empty scan requires no
probe. An explicit header candidate remains safe but redundant.

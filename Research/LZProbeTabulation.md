# Tabulate by the number of remaining edges

At layer zero store the empty order. At layer d+1 enumerate each
remaining list of that length and retrieve each one-key deletion
from layer d. Form the parent by
[merging child frontiers](LZProbeRankStep.md). The immutable
layer variable is shared by all parents.

[ProbeTabulation](../RCompress/Algorithms/Waves/ProbeTabulation.lean) proves that every requested child occurs in the previous
layer and that the pending workloads agree by the
[erase identity](LZProbeRemainder.md). Association-list lookup
returns the constructed value for each such key. This prevents
the total fallback for missing cells from silently narrowing the
answer set.

[JDPStudy](../JDPStudy.lean) checks four workload families and verifies the scores of
all returned orders. Reproduce [JDP](Data/JDP.csv) with `lake exe JDPStudy | cmp - Research/Data/JDP.csv`. Rolling layers
avoid retaining every intermediate frontier. The list of state
keys remains resident and the lookup is linear in layer size.

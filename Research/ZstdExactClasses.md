# Exact finite-horizon header counts

## Minimal state counts at horizon h

For exact additive header fees with arbitrary count advances
through h, the numbers of residual states are

| Meter | Required states |
| --- | --- |
| Mixed literals | 1 + min(h,4096) |
| One-symbol literals | 1 + min(h,4095) + [h ≥ 32] |
| Sequences | 1 + min(h,32511) + [h ≥ 1] |

The brackets are zero or one. [ExactClasses](../RCompress/Formats/Zstd/Joint/ExactClasses.lean) enumerates each ordinary
distance once. The representative is the last threshold minus
the distance. In the two cases with a genuine opening charge
the ordinary range excludes count zero. An exceptional index
when present is represented by zero. The short uniform
opening can use distance one with no extra index.

`irreducible` handles arbitrary state types. If two
representatives shared a state and only a paid amount
differed, their future increments would have to agree.
[Exact classification](ZstdExactKeys.md) and recovery then
force equal indices. This is an isolated counter result.
Reachability, a requirement to compare only order, or
rounding at the physical byte boundary can remove distinctions
for a complete search.

## Image test

[ZCensusStudy](../ZCensusStudy.lean) sets array flags for every count through each final
threshold and checks the representative of every enumerated
index. At h=32 the counts are 33, 34 and 34. The last
distinctions occur at h=4096, 4095 and 32511 respectively.
Reproduce [ZCensus](Data/ZCensus.csv) with `lake exe ZCensusStudy | cmp - Research/Data/ZCensus.csv`. A dense implementation can
reserve the code immediately after the ordinary range for
an exceptional state only when needed.

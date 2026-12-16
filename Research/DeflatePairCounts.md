# Restart the zero-gap census at real changes

[PairCounts](../RCompress/Formats/Deflate/Coupled/PairCounts.lean) restricts the [command census](DeflateDetailedCensus.md)
to an isolated zero gap. The first command cannot be a repeat
of a prior zero, so changing an absent predecessor to a one
does not change the spelling. This allows the same bound to
apply before the literal and after it.

Keep separate counts for each gap. For a gap of length g and
command charge c, let R, L, Z and J have their previous
meanings. Then

    g ≤ 138L + 6R + Z + 9J
    2g ≤ 5c + 236L.

If g is positive, L + Z is positive. This last condition is
lost when the two gaps are merged before the census.
[KCCountPairStudy](../KCCountPairStudy.lean) replays the constructive gap programs in [KCCountPair](Data/KCCountPair.csv). Reproduce with `lake exe KCCountPairStudy | cmp - Research/Data/KCCountPair.csv`.

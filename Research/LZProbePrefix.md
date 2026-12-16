# Recover the exact prefix through first success

[ProbePrefix](../RCompress/Algorithms/Waves/ProbePrefix.lean) defines the rank as the length of the prefix ending with
the first success, or the length of the complete list if none
succeeds. A nonempty order charges one for its first element.
Success ends the scan, while failure adds the remaining rank.

For an unavailable suffix with a positive fee predicate, the
actual [first-hit algorithm](LZProbeScan.md) has exactly this
prefix and one final shared query. The lemma uses no approximation
by average distance or count of enabled matches.

[JHitStudy](../JHitStudy.lean) checks the rank against the first successful index obtained
by direct search. Where a success exists it also compares the
complete trace, including the header position. Reproduce [JHit](Data/JHit.csv)
with `lake exe JHitStudy | cmp - Research/Data/JHit.csv`. The rank counts occurrences. Applying it to distinct
probe cost requires an order without repeated keys.

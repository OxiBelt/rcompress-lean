# Keep one covering representative per compact key

Initialize an optional distance array of the size given by the
[learned key bound](DeflateLearnedAntichain.md). Ignore distances
outside the active code domain. For a live one, address its
unique cell. On collision retain the incumbent when it can
replace the newcomer, otherwise write the newcomer. The key
theorem guarantees comparability within that cell.

[SkylineBuckets](../RCompress/Formats/Deflate/Learned/SkylineBuckets.lean) proves the complete membership and coverage invariant
inductively. Only the chosen cell can change. Existing covered
distances retain a replacement by transitivity. There is no need
to store losing candidates inside a cell.

[JBankedStudy](../JBankedStudy.lean) checks membership and local coverage separately from
later inter-cell pruning. Reproduce [JBanked](Data/JBanked.csv) with `lake exe JBankedStudy | cmp - Research/Data/JBanked.csv`. The
reference recomputes book metadata in the key definition. A port
should capture the missing-price rank and width cutoff once,
then price lookups separately from the number of collisions.

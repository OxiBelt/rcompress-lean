# Pointwise optimality with a two-read cap

[NibbleOptimal](../RCompress/Formats/Deflate/Coupled/NibbleOptimal.lean) exploits the [forced root](DeflateNibbleRoot.md).
When the immediate answer is absent, the function `partner`
identifies another legal window with the same first observation.
The kernel verifies inequality of the two origins and agreement
at byte eight. A plan giving an immediate answer would return
that answer for both. The proposed plan uses exactly two
observations in this case. At a singleton it already meets
the absolute one-read minimum.

[KNBestStudy](../KNBestStudy.lean) groups all origins by byte eight independently of
the hand-coded partner map. [KNBest](Data/KNBest.csv) gives bucket size and
a collision witness for every non-singleton. Pointwise
dominance transfers to arbitrary nonnegative weights under
the same worst-case constraint. Reproduce with `lake exe KNBestStudy | cmp - Research/Data/KNBest.csv`.

# Prove the directional tests keep exactly the winners

Split the list around the candidate of interest. No copy with
its exact key can appear in either side. Use the
[split theorem](DeflateSkylineScan.md) to express survival through
the exclusive left lane maximum and right price minimum.

The [directional law](DeflateSkylineOrder.md) turns a failed
left test into an earlier dominator, and a failed right test
into a later one. Conversely, strict success on both rules out
every other dominator. [SkylineFilter](../RCompress/Formats/Deflate/Learned/SkylineFilter.lean) proves the equivalence without
referring to insertion-prune winners.

[JInteriorStudy](../JInteriorStudy.lean) compares the complete list with a direct filter testing
every other occupied point. Reproduce [JInterior](Data/JInterior.csv) with `lake exe JInteriorStudy | cmp - Research/Data/JInterior.csv`. The
independently measured preference-call count belongs to
insertion pruning on the same occupied list, excluding construction
of the bank.

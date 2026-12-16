# Forget older distances in the predicted tariff

## Why walk backwards

The [normal token oracle](ZstdMergeOracle.md) needs
only a deterministic offset trace, but the direct
search visits parse suffixes first. Their entering
anchor is unknown. For one unresolved offset remember
the distinct preceding copy distances already found
inside that suffix, newest first.

[DeferredPrior](../RCompress/Formats/Zstd/Reverse/DeferredPrior.lean) proves two identities. An additional older
occurrence of either known distance has no effect.
An older third distinct distance d before a pair (a,b)
fixes the anchor to (a,b,d) regardless of the original
triple. Both laws apply to the auxiliary move-to-front
anchor. They do not assert that every actual repeat
transition has the same effect.

[UPriorStudy](../UPriorStudy.lean) varies the distance alphabet from one through
seven, including every starting triple. The test covers
107,148 resets and 53,340 equality checks for reused
distances. Reproduce [UPrior](Data/UPrior.csv) with `lake exe UPriorStudy | cmp - Research/Data/UPrior.csv`.

A prospective reverse implementation can stop carrying
an offset dependency at the third distinct distance.
The remaining obligations are to account for earlier
self-references, literal status and the terminal update,
and to bound the number of unresolved requests.

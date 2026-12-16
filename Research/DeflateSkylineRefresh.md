# Refresh on demand across match lengths

Apply all activations at the new length. For an unsupported
length, retain the bank and postpone any needed scan. Otherwise
read the [cached frontier](DeflateSkylineCache.md) and attach
the current length to the stored distances. The cached object
contains distances only. Reusing previously constructed tokens
with an old length would change the source expansion.

[SkylineRefresh](../RCompress/Formats/Deflate/Learned/SkylineRefresh.lean) maintains the cache proof together with exact equality
to the eager scalar or parallel recurrence. [JEpochStudy](../JEpochStudy.lean) compares
the lazy tree with the eager scalar implementation. Reproduce
[JEpoch](Data/JEpoch.csv) with `lake exe JEpochStudy | cmp - Research/Data/JEpoch.csv`. At width eight and length 64 the dense book
has ten representative changes and just one refresh.

Constant input tends to give many matching spans with a common
long endpoint. This is a favorable case for batching. The controls
with distinct endpoints are needed before deciding on the cache.

# Bound refreshes by actual slot changes

Initialize the empty bank with a known empty frontier.
A slot change clears the stored list and supplies one refresh
credit. An unchanged update leaves the list available. A read
reuses a present value. The first read of a missing value
recomputes it, consumes one credit and installs the result.
Several changes may share this one refresh.

[SkylineCache](../RCompress/Formats/Deflate/Learned/SkylineCache.lean) proves both cache validity and the numerical invariant,
including batches of arbitrary size. The number of changes
during a batch is at most its length. No input order or history
distribution is needed for this amortized statement.

[JSkyCacheStudy](../JSkyCacheStudy.lean) checks against an eager table using batches from one
to 32 offers and both scan methods. Reproduce [JSkyCache](Data/JSkyCache.csv) with `lake exe JSkyCacheStudy | cmp - Research/Data/JSkyCache.csv`.
Combining batches would be unsafe if a caller needed the frontier
between updates. Merge updates only across genuinely unused
intermediate lengths.

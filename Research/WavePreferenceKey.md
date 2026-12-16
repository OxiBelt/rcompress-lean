# Partition preference tests by a compatible key

## Which comparisons are necessary

The earlier [list lower bound](WaveFrontierOutputCost.md)
motivates routing each proposal directly to potential
competitors. A valid key needs only the implication
that comparable candidates have equal keys. The converse
would incorrectly treat collisions as comparable.

[PreferenceKey](../RCompress/Algorithms/Waves/PreferenceKey.lean) proves the exact projection of a single insertion
onto a bucket, even if the input list has duplicates or
is not yet a frontier. In the affected bucket the
original comparison still runs. Outside it every
candidate is incomparable with the new one, so the
filtered sequence is unchanged.

[HKeyStudy](../HKeyStudy.lean) sweeps the number of buckets from one through
sixteen on a sample preference whose score only orders
items in the same group. It also tests an unused bucket.
Reproduce [HKey](Data/HKey.csv) with `lake exe HKeyStudy | cmp - Research/Data/HKey.csv`. A constant key is legal
and collapses to a single list. Good separation affects
work, while full comparisons determine correctness.

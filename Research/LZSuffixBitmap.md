# Track relative suffix occupancy in a rolling bitmap

With w slots and current value m, insert a row with nonempty
indicator b by computing (2m+b) modulo 2^w. Position d−1 gives
the bit for one-based age d. Initialize the recent-row array and
bitmap with empty data.

[SuffixBitmap](../RCompress/Algorithms/Waves/SuffixBitmap.lean) proves agreement for the new bit and for each older bit by
separating the low bit from the shifted integer. The corresponding
ring proofs use distinct physical slots for every surviving age.
Initialization covers the part of the ring that has never been
written. With capacity zero the invariant has no legal read and
the bitmap remains zero.

[JMarkStudy](../JMarkStudy.lean) mixes empty and nonempty values and checks all ages after
each insertion, including word and wrap boundaries. Reproduce
[JMark](Data/JMark.csv) with `lake exe JMarkStudy | cmp - Research/Data/JMark.csv`. Lean natural numbers avoid host shift-width
assumptions. A future multiword update must explicitly propagate
the carry and clear unused high bits. The proof bounds information
in the bitmap, excluding array memory and word alignment.

# Jointly optimal header checkpoints

The [exact live population](GzipHeaderMinimum.md)
lies only slightly above 2^49. Storing every header
in its own field costs 50 bits each. [HeaderPacking](../RCompress/Formats/Gzip/HeaderPacking.lean) asks
for the minimum joint capacity of n independent,
ordered lanes.

## Product code

For a per-lane alphabet of size M, use the index
as a base-M digit. Ordered tuples give M^n different
values. The lower bound uses distinguishable live
prefixes independently per coordinate. The packed
reader recovers the requested lane and can resume
on an arbitrary continuation. A replacement
changes only the selected digit. Separate results
also cover the alphabet with two terminal states,
for observations that distinguish them.

The least width b satisfies M^n ≤ 2^b. For the
live population and the alphabet with two more
values, the kernel compares the larger population
at n = 117 and the smaller at 118. Monotonicity
then yields the exact threshold. Every positive
batch needs at least 49n+1 bits, with equality
precisely through 117. The empty tuple has one
value and needs no bits.

## Costs and evidence

Packing uses multiply and add operations, and a
digit query uses a power, quotient and remainder.
The reference operations are on natural numbers.
A large joint code can cross many words, so this
storage optimum is not a constant-work guarantee.
For a future implementation choose a batch limit
with the intended arithmetic width and access
pattern in mind. Keep independent slots among the
options for frequent, unrelated updates.

[CPackStudy](../CPackStudy.lean) checks 20 batch sizes through 256 and
205,526 unaffected-lane combinations. Nine lanes
need 442 bits instead of 450, saving one 64-bit
word. At 64 lanes both representations occupy
50 words despite a 63-bit reduction. At 117
lanes the packed width is 5,734 bits, requiring
90 words instead of 92. The next size needs
5,784 bits.

Replay [CPack](Data/CPack.csv) with `lake exe CPackStudy | cmp - Research/Data/CPack.csv`.

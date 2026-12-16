# Read the region by binary lifting

## Read an address in bounded work

[DenseRead](../RCompress/Formats/Zstd/Joint/DenseRead.lean) tabulates the [region starts](ZstdGroupSpace.md).
For an address in group g, a start is at most that address
exactly for indices through g. Use 2⁴⁰ as the out-of-range
comparison sentinel. Starting from zero, try successive
powers of two in descending order. Accept an increment
precisely when the predicate is true.

If the group count fits 2^d, d scalar probes suffice.
For width 128, six probes and one final start lookup recover
the group and the local index. Decoding then uses the local
mixed-radix inverse. The proof covers all local coordinates
inside the reserved volume. Membership in the tighter set
of actual token states requires additional conditions.

## What the counts mean

[ZUnrankStudy](../ZUnrankStudy.lean) checks five addresses per group at nine widths.
For 37 groups the 185 examples use 1,110 binary probes.
Starting a scalar linear scan at index zero takes 3,695
comparisons counting the first unsuccessful probe if present.
Reproduce [ZUnrank](Data/ZUnrank.csv) with `lake exe ZUnrankStudy | cmp - Research/Data/ZUnrank.csv`. The sample gives equal weight
to each region, irrespective of its size or reachability.

The general table builder evaluates prefix sums separately,
so it can take quadratic setup work in the region count.
A future implementation can emit the fixed array once or
accumulate one running sum. Neither lookup count includes
local division, table construction or cache costs.

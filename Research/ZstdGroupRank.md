# A reversible rank in each coding region

## Within-region addresses

For a [coding region](ZstdLayoutRegion.md) with extents
A, B, C, D and coordinates a, b, c, d, assign the number

    a + A (b + B (c + C d)).

[GroupRank](../RCompress/Formats/Zstd/Joint/GroupRank.lean) proves both inversions, the product bound, validity
of digits recovered from in-range numbers and separation.
The region may include unreachable positions. The arithmetic
bijection concerns the whole local rectangle and provides
an exact count of the slack we choose to tolerate.

[ZOrdinalStudy](../ZOrdinalStudy.lean) checks 21,578 values from the small grid, followed
by the first two, middle and last indices of every region
at five widths. A width of 128 uses 37 groups. The local
volumes sum to 1,096,896,573,456. Reproduce [ZOrdinal](Data/ZOrdinal.csv) with `lake exe ZOrdinalStudy | cmp - Research/Data/ZOrdinal.csv`.

Three nested products and sums suffice for encoding. Local
decoding needs three quotient and remainder pairs. The
region controls these divisors, so a future implementation
can precompute them. This step does not identify the
region of a global number or validate a block.

# Pack the offset ledger into one bounded integer

## Mixed radix with zero padding

Use the [three distance fields](ZstdDeferredKey.md)
as the low digits in radix D+1, first target least
significant. Pack the five flags as a number in
0 through 31, in order of the three positive flags,
terminal flag and reversal flag. [DeferredPack](../RCompress/Formats/Zstd/Reverse/DeferredPack.lean) proves the
digit divisions and inverse equation and checks every
flag combination by reduction.

The decoder of this intermediate layout projects
missing targets according to the first zero. It is
an inverse on the image but is not itself a validity
test for arbitrary integers. Writing a compact internal
cache entry needs either trusted construction or an
additional canonicality check.

[UPackStudy](../UPackStudy.lean) enumerates all patterns at caps zero through
seven and checks inverse and collision behavior.
At cap seven the largest actual code is 16,373.
Reproduce [UPack](Data/UPack.csv) with `lake exe UPackStudy | cmp - Research/Data/UPack.csv`. A generic hash table can
use the integer directly as the offset part of a
candidate key. Other state fields still matter.

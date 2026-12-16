# Bound the learned price alphabet by 27

## Lift the local address to a population bound

Map any duplicate-free list of supported charges into
the [ordered address space](DeflateDistanceOrdinal.md).
The map is injective there, and the image is contained
in the list of indices zero through 26. [DistanceMaximum](../RCompress/Formats/Deflate/Learned/DistanceMaximum.lean) proves
the length bound without assuming a particular order
on the original distance symbols.

[JPeakStudy](../JPeakStudy.lean) compares this alphabet with the direct list
of prices from twenty-four synthetic histograms.
Several active symbols can share one index. Reproduce
[JPeak](Data/JPeak.csv) with `lake exe JPeakStudy | cmp - Research/Data/JPeak.csv`. The sampled trees may be far from
the worst case and the theorem does not suggest
allocating a dense table unconditionally.

This bound applies to charge diversity for the distance
portion alone. Different match lengths pay different
length fees, and some equal-cost copies can differ
in the decoder's legal partition set.

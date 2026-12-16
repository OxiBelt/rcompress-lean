# Bound every independent distance set by 27

Every pair with equal fee is comparable by its capped capacity.
Every pair with equal capped capacity is comparable by fee.
Thus all distances at least w compete for one surviving place.
Among shorter incomparable distances, increasing distance strictly
increases the price.

[LearnedDistanceOrder](../RCompress/Formats/Deflate/Learned/LearnedDistanceOrder.lean) maps an incomparable list to a duplicate-free list of
supported prices and invokes the
[distance alphabet limit](DeflateDistanceMaximum.md).
The reference procedure first rejects inactive or out-of-range
distances, then uses the generic preorder insertion algorithm.
It is a convenient baseline even though the number of comparisons
can be large.

[JRankedStudy](../JRankedStudy.lean) samples endpoints and midpoints of every band and checks
coverage as well as the far count. Reproduce [JRanked](Data/JRanked.csv) with `lake exe JRankedStudy | cmp - Research/Data/JRanked.csv`.
The 27 bound applies to one equal-length group. It counts
representatives before combination with suffix labels. A narrower
width can make this ceiling loose.

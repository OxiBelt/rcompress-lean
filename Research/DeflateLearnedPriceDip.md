# Disprove nearest-only matching beyond the width

In a fixed distance alphabet with monotonically increasing prices,
one may search for the nearest representative after the lane
capacity has saturated. A learned canonical alphabet can make
a farther symbol shorter. The cap guard alone cannot restore
price monotonicity.

[LearnedPriceDip](../RCompress/Formats/Deflate/Learned/LearnedPriceDip.lean) checks a concrete 157-bit header with three active distance
symbols. The first two copies need 169 bits, while the third
takes 168. The physical oracle retains (21,2) only. Removing
the farthest match while leaving the literal path available
gives (22,2).

[JUnequalStudy](../JUnequalStudy.lean) checks all three single-copy wires and verifies the
header against the generating histogram. Reproduce [JUnequal](Data/JUnequal.csv) with
`lake exe JUnequalStudy | cmp - Research/Data/JUnequal.csv`. For the saturated far class, choose by actual charge.
Only ties may be broken by distance without changing the two
modeled coordinates.

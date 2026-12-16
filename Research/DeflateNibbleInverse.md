# Search fixed probes over the first eleven bytes

[NibbleInverse](../RCompress/Formats/Deflate/Coupled/NibbleInverse.lean) verifies a direct byte materialization. Compare the
integer obtained from the generated little-endian bytes with
the arithmetic tail. The independent field relation fixes
both length and value. This avoids a runtime bit-packing
stage on the specialized route.

[KNInverseStudy](../KNInverseStudy.lean) constructs all 242 resulting leads, checks them against
the original writer, then enumerates subsets of the first
eleven offsets. Eleven is the shortest lead length. It avoids
reading an unknown payload as part of the identification key.
The integer concatenation of at most four bytes is injective
on projected byte tuples. Distinctness is counted over the
whole header catalogue.

[KNInverse](Data/KNInverse.csv) records the best cardinality and number of equally good
subsets for each size. Three adjacent bytes identify an origin
among the templates. A general input still needs validation. Reproduce with `lake exe KNInverseStudy | cmp - Research/Data/KNInverse.csv`.

# Recover the omitted coding fields

## Reconstruct from local data

[DenseCode](../RCompress/Formats/Zstd/Joint/DenseCode.lean) recovers a [region placement](ZstdLayoutRegion.md)
using only the common position and group width. In the
raw and final cases recompute the sequence index from
zero or one. The final literal class is zero. For earlier
matches recover both classes by division and remainder
modulo three. An exceptional literal index forces zero
literal bytes and hence an empty leading run. A positive
distance uses the group number and remainder to reconstruct
the shift. Unfold the reversed sequence field using the row.

This works across different source classifications. For
two eligible states in the same row, equality of their
[global addresses](ZstdGroupSpace.md) is equivalent to
equality of the complete positions. A search can use the
packed value for equality checks. The representation is
not claimed to preserve the price order numerically.

## Cases

[ZDenseStudy](../ZDenseStudy.lean) checks 208 raw, 624 final and 13,824 earlier-match
states at widths 64, 128, 133 and 134. The positions include
the first and last admitted horizons for each fixture.
Reproduce [ZDense](Data/ZDense.csv) with `lake exe ZDenseStudy | cmp - Research/Data/ZDense.csv`. The result so far reconstructs
from known local coordinates. A standalone decoder for an
address must still locate its region.

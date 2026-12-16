# A 49-bit residual coding key

## Fixed fields

The [residual parser](ZstdResidualSolver.md) holds an unfinished
entropy state, two optional header distances and the position.
Supply the position once for the row. Zero encodes an exceptional
index, and the ordinary distance j is encoded by j+1.
Shift the sequence index by thirteen bits and the delayed state
by twenty-eight. This uses the previously proved 21-bit delayed
state bound. [ResidualProfile](../RCompress/Formats/Zstd/Joint/ResidualProfile.lean) proves that conversion to a 49-bit vector
loses no information when the token list has at most 131,072
entries. The source-length limit implies that condition for
legally expanding streams.

[ZPackedStudy](../ZPackedStudy.lean) checks 210 arbitrary layouts, comparing the full
natural-number value to its bit-vector image and recovering
all fields. Reproduce [ZPacked](Data/ZPacked.csv) with `lake exe ZPackedStudy | cmp - Research/Data/ZPacked.csv`. Some test positions
are artificial. The representation proof permits them because
the independent field bounds do not assume a relationship
between suffix length and current position.

This is storage for an equality key. The paid amount, decoder
room, issue count and witness are separate. Aligned storage
can use a 64-bit word and leave fifteen bits spare, or compare
the three fields directly. Neither the Lean object's footprint
nor a real cache benefit follows from the field widths.

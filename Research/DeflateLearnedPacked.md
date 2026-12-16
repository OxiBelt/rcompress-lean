# Read three packed arrays in 307 bytes

[LearnedPacked](../RCompress/Formats/Deflate/Learned/LearnedPacked.lean) packs the [logical fields](DeflateLearnedQuote.md) in
least-significant-bit order within each array. Each array begins
on a byte boundary. For an index i of width w use bit position
w×i. The general [field window](../RCompress/Algorithms/FieldWindow.lean)
lemma specializes to at most two adjacent bytes because the offset
is at most seven and w is at most five. Shift away the offset and
reduce modulo 2^w. A missing high byte reads as zero.

That last convention matters at array ends. In a future native
reader use a checked terminal access or explicitly allocated padding.
The 307-byte count excludes any such extra padding, array headers,
the book itself and the separate block charge. The size theorem
counts array elements of type UInt8. It does not describe Lean heap
overhead. At most two fields are needed per copy.

[JSlabStudy](../JSlabStudy.lean) builds all three arrays for each model and compares against
the logical reader on 34,304 tokens per book. Reproduce [JSlab](Data/JSlab.csv) with
`lake exe JSlabStudy | cmp - Research/Data/JSlab.csv`. Direct indexing of the length is the principal advantage.
The length table alone consumes 160 bytes despite just 29 distinct
length symbols.

# Recover prices from 158 bytes of widths

[LearnedNibbles](../RCompress/Formats/Deflate/Learned/LearnedNibbles.lean) retains each width even at a missing symbol, including an
explicit zero for a trailing omitted entry. The table includes
end-of-block at index 256 and starts distance widths at 286.
The proof reduces a four-bit slice to one byte at ⌊i/2⌋. Even
indices use the low nibble. Odd indices use the high nibble.
This avoids a second-byte request even at the last field.

Compute the length and distance symbols independently with the
[arithmetic mapping](../RCompress/Algorithms/DeflateBands.lean).
A positive stored width gets its extra count added. If either
field was missing, the copy is ineligible. The symbol widths
already stored in a writer could supply some of this information.

[JNibbleStudy](../JNibbleStudy.lean) first checks all stored fields against the original list,
including both positions of every byte, then compares token prices
against the expanded lookup. Reproduce [JNibble](Data/JNibble.csv) with `lake exe JNibbleStudy | cmp - Research/Data/JNibble.csv`. The
seven-byte saving over the [precharged pair](DeflateLearnedSymbols.md)
comes with two potential additions and absence checks. Neither size
nor the number of byte requests measures elapsed time.

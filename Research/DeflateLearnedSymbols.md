# Pack precharged symbols in 165 bytes

Several consecutive lengths use the same code and number of extra
bits. For length symbol index i starting at zero, the count is
max(0, ⌊i/4⌋−1) except at index 28 where it is zero. [LearnedSymbols](../RCompress/Formats/Deflate/Learned/LearnedSymbols.lean) checks
this formula against the bands and uses the verified arithmetic
symbol mapping. Applying the ordinary formula at 258 would charge
six spurious bits.

Retain the 128-byte literal slab. Append all 30 distance charges to
the 29 length charges before packing the 59 five-bit entries. They
need 295 bits in 37 bytes. Separate rounding would take 38. The
first distance starts at bit 145. Each probe uses one or two bytes
of the slab under the same terminal convention as the
[307-byte reader](DeflateLearnedPacked.md).

[JSymbolPriceStudy](../JSymbolPriceStudy.lean) compares the result with direct length indexing. Reproduce
[JSymbolPrice](Data/JSymbolPrice.csv) with `lake exe JSymbolPriceStudy | cmp - Research/Data/JSymbolPrice.csv`. Replacing the expanded table saves 142 bytes
per active model but adds a length-to-symbol computation for each
copy. A matcher that already records the symbol may share that
work. Reusing an earlier symbol requires the same band convention.

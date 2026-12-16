# Bound live suffix metadata by 258 bits

Choose min(258,N) slots for N source bytes. [LearnedBitmap](../RCompress/Formats/Deflate/Learned/LearnedBitmap.lean) combines the
graph span bound with the [relative bitmap](LZSuffixBitmap.md).
The suffix age is the physical token size. It is positive and no
larger than the remaining input or the DEFLATE span. This lets
the parser use the exact hint law on every graph edge without
consulting the row to establish eligibility.

Induction on completed rows identifies the cached arrays of the
two parsers. Final closure preserves ordered witnesses. The
metadata fits in 33 bytes if stored tightly, or five 64-bit words.
This describes storage volume only. Updating five words may be
unattractive on a dense workload.

[JPresenceStudy](../JPresenceStudy.lean) compares all readable ages with the physical rows and
checks the complete result against the fused solver. Long cases
use depth zero to isolate rolling behavior, while the shorter
ones include matches at depth eight. Reproduce [JPresence](Data/JPresence.csv) with `lake exe JPresenceStudy | cmp - Research/Data/JPresence.csv`.

# Prove an eight-point capacity per byte count

Let a point have bit count b and issue count j. Map it to b modulo
eight. Two equal residues within the same byte ceiling imply equal
bit counts. Their issue counts are comparable, so efficiency forces
the same price. The residue map is therefore injective.

[LearnedRunBuckets](../RCompress/Formats/Deflate/Learned/LearnedRunBuckets.lean) bounds the length of a duplicate-free list by the eight
possible residues and exhibits eight distinct witnesses in the
[same byte bucket](DeflateLearnedRunFront.md). The bound concerns
distinct prices. There may be many physical parses or schedules
realizing one price. Additional incomparable coordinates can
change the result.

[JColWidthStudy](../JColWidthStudy.lean) tests twenty combinations of width and seed choice.
Reproduce [JColWidth](Data/JColWidth.csv) with `lake exe JColWidthStudy | cmp - Research/Data/JColWidth.csv`. At narrow widths these observations
motivate a separate proof because the source-wide placement
argument no longer applies.

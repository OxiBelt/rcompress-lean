# Prove a sharp minimum of four combined bytes

An ordinary backward reference needs a prior byte and at least
three new bytes. When the combined available length is at most
three, every step must therefore emit a literal. Induction on
expansion determines the entire list from the source.

All spellings under one learned book now have the same unpadded
length. Consequently a smaller issue count after rounding would
already have dominated before rounding. [LearnedMinimal](../RCompress/Formats/Deflate/Learned/LearnedMinimal.lean) combines this
lower bound with the [four-byte example](DeflateLearnedRounding.md).
The statement concerns a fixed transmitted header. Mixing books
introduces different costs for an identical token list.

[JMinimalStudy](../JMinimalStudy.lean) enumerates all binary strings of combined length up to
four, every split into preset and source, and three widths.
Reproduce [JMinimal](Data/JMinimal.csv) with `lake exe JMinimalStudy | cmp - Research/Data/JMinimal.csv`. The proof applies to arbitrary byte
values. The test's choice of one book limits its ability to find
seeded examples under other budgets.

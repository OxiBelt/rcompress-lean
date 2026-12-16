# Reflecting sparse decisions through the block list

[ReverseMarks](../RCompress/Formats/Zstd/Templates/Schedule/Robust/ReverseMarks.lean) uses the range invariant on valid countdowns. An out-of-range mark would be clipped by natural-number subtraction. The proof of exact reflection therefore requires a valid route.

Skip unmarked blocks. Each mark requires its original origin and one reflected integer. The order reversal is necessary for the destination countdown. A reverse-linked list can be rebuilt in one pass over its marks, and applying reflection again restores the exact witness.

[KRMarksStudy](../KRMarksStudy.lean) records restored logs and the smaller number unchanged by one reflection in [KRMarks](Data/KRMarks.csv). Reproduce with `lake exe KRMarksStudy | cmp - Research/Data/KRMarks.csv`.

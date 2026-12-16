# A free table for every adverse tie batch

[GuaranteedTie](../RCompress/Formats/Zstd/Templates/Schedule/Robust/GuaranteedTie.lean) uses a path that keeps every spacer plain and selects the final 38-byte tie chunk. With an empty table it ties the ordinary minimum. With the matching table it reuses the book, and the credit theorem rules out any further reduction. No other active origin is available.

After a single commitment the induction remains in the matching state. The final batch can use its ordinary optimum. Thus the sum of reported risks is zero for the whole family. This is stronger than showing that a particular tie preference helps on two repeated blocks.

[KRCureStudy](../KRCureStudy.lean) varies the number of spacers, both initial states and four caps in [KRCure](Data/KRCure.csv). Reproduce with `lake exe KRCureStudy | cmp - Research/Data/KRCure.csv`.

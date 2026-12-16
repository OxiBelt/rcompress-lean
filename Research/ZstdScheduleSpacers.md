# Equal-width batches that never install a table

[WorstCase](../RCompress/Formats/Zstd/Templates/Schedule/WorstCase.lean) uses 38-byte spacers made of 37 zeros followed by 255. Their spread rules out every paired book and the last byte rules out plain RLE. The final 38-byte chunk of the batch has 37 copies of 240 followed by 255. It forces origin 240 but does not repay installation until a future batch.

The inactive spacers preserve the exact continuation profile. One final tie is resolved in favor of the common plain choice. The resulting empty exit repeats the same decision indefinitely. This is a consequence of a specified tie policy. Other online rules can behave differently.

[KQRegretStudy](../KQRegretStudy.lean) records the billed amount and empty exit sentinel in [KQRegret](Data/KQRegret.csv). Reproduce with `lake exe KQRegretStudy | cmp - Research/Data/KQRegret.csv`.

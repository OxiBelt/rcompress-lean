# Putting the two visible counts back

[PrefixCost](../RCompress/Formats/Zstd/Huffman/Reduction/PrefixCost.lean) allows the first count to be zero. Since the second is active, a first zero requires just the fixed empty continuation for its zero run. No run can reach across the second count into the tail. That condition is why the reduction assumes the observation sequence includes one.

The price identity includes the signed counts and their absolute mass debits. The accuracy field remains unchanged, and rounding the combined count bits preserves the inequality. Keep a separate path for alphabets missing the second symbol.

[KOPrefixStudy](../KOPrefixStudy.lean) includes zero, reserved and positive head values in [KOPrefix](Data/KOPrefix.csv). Reproduce with `lake exe KOPrefixStudy | cmp - Research/Data/KOPrefix.csv`.

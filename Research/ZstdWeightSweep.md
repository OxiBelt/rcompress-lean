# One FSE update per additional origin

[IncrementalCost](../RCompress/Formats/Zstd/Huffman/Reduction/IncrementalCost.lean) observes that the word at origin a+1 is zero followed by the word at a. The backward FSE recurrence processes the shared suffix first. Initialize the last two ones, apply thirteen further updates for the remaining ones, then extend the cursor 240 times by zero. The swap of state coordinates in each extension accounts for the alternating parity.

Separate scalar forecasts would visit the sum of a+13 over 241 origins, or 32,053 update positions. The sweep needs at most 253 actual transitions per table. Failed transitions propagate an empty result. Table preparation, output row storage and pricing the count description are separate costs.

[KOVerticalStudy](../KOVerticalStudy.lean) compares all cursor states against scalar recomputation in [KOVertical](Data/KOVertical.csv). Reproduce with `lake exe KOVerticalStudy | cmp - Research/Data/KOVertical.csv`.

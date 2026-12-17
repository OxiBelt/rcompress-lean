# Range-assisted ordinary and Shared decoding

[RangeIntegration](../RCompress/Formats/Brotli/Snapshots/Order/RangeIntegration.lean) uses equality of the frozen builders to transfer the success relations and the pool bound. Only dictionary mask preparation changes. A failed read can still fall back to the original dictionary outside the cached prefix. The proof preserves the output condition explicitly.

[MRRowsStudy](../Experiments/MRRowsStudy.lean) includes all 21 word lengths at both caps and 3,348 short-budget rejections. The smaller cap includes 577 cases outside its prefix per decoder. In [MRRows](Data/MRRows.csv), the same retained amount is repeated for each word length of one pool. At cap 257 the all-unit result is three bytes below the seven-period menu. These payloads exclude the range and order setup workspace. Reproduce with `lake exe RangeRowsStudy MRRows | cmp - Research/Data/MRRows.csv`.

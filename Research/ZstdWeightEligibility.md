# One admission test and a zero-support bit

[StaticAdmission](../RCompress/Formats/Zstd/Huffman/Reduction/StaticAdmission.lean) proves the observation word contains one at every origin and contains zero precisely at positive origins. All lengths stay within the structural limits. Table validity and support for the fifteen-one base can therefore be checked once. An absent zero row need not discard a possible origin-zero winner.

The compressed size cutoff is still a per-origin test. An admission bit cannot replace it. Retain the separate direct-weight path for all origins within its explicit-count limit.

[KOQuoteStudy](../KOQuoteStudy.lean) reports the number admitted structurally, including the exceptional first position, in [KOQuote](Data/KOQuote.csv). Reproduce with `lake exe KOQuoteStudy | cmp - Research/Data/KOQuote.csv`.

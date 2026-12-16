# A complete no-match block transition

[LiteralBlock](../RCompress/Formats/Zstd/Templates/LiteralBlock.lean) derives the no-match transition from the complete literal section, the zero sequence count and the execution rule for final literals. The prior history is arbitrary. This lets the caller insert such a block after a raw, RLE or coded predecessor without simulating its earlier output again.

The wrapping lemma supplies the six-byte unknown-size standard frame header, an empty dictionary and no checksum. A caller must separately supply a valid terminal-bit chain and the decoded block transfer starting from the initial tracks. Arbitrary header variants belong to the general reader.

[KPSingleBlockStudy](../KPSingleBlockStudy.lean) gives the two policy outcomes for each setting in [KPSingleBlock](Data/KPSingleBlock.csv). Reproduce with `lake exe KPSingleBlockStudy | cmp - Research/Data/KPSingleBlock.csv`.

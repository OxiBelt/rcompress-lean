# Finishing a compressed block with no sequences

[EmptySections](../RCompress/Formats/Zstd/Templates/EmptySections.lean) writes the literal section and then a single zero byte. The block has compressed kind 2. Its size field counts both parts. The final-byte choice is justified by the independent sequence-section relation from [RFC 8878 §3.1.1.3.2.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2.1).

The zero sequence count leaves the entire pool as final literals. Retain sequence tables and repeat offsets while installing the selected literal book. Do not silently omit the count when calculating a block crossover.

[KPPureStudy](../KPPureStudy.lean) records fresh and inherited cases through the block limit in [KPPure](Data/KPPure.csv). Reproduce with `lake exe KPPureStudy | cmp - Research/Data/KPPure.csv`.

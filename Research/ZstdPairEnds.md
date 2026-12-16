# Reducing the four slices to four end conditions

[FourMarkers](../RCompress/Formats/Zstd/Huffman/Pairs/FourMarkers.lean) combines the four single-stream success tests. Given the extent witness, success requires one flag test per slice. For odd lane lengths its low nibble is unconstrained, so an exact validator accepts sixteen end values. Checking equality with one fixed end value would reject legitimate odd payloads.

This criterion omits content output. A caller can validate a resident flat-book payload before committing other work, or fuse data extraction with flag checking in the scalar path. If the enclosing protocol requires integrity verification, continue through the checksum step.

[KLPartsStudy](../KLPartsStudy.lean) reports accepted and expected counts in [KLParts](Data/KLParts.csv). Reproduce with `lake exe KLPartsStudy | cmp - Research/Data/KLParts.csv`.

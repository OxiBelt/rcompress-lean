# Reuse the same compressed payload after a count rewrite

[QuoteInvariance](../RCompress/Formats/Zstd/Huffman/Reduction/QuoteInvariance.lean) derives positive mass for every symbol in the original trace. That mass is unchanged at the two visible indices. Both tables therefore meet the required layout obligations there, so the cell transport theorem applies even to a rival's arbitrary terminal choices.

This is a byte-preservation result for the compressed weight payload. The count prefix and total tag may change. A reader that sees a higher symbol leaves the binary hypothesis, so this result does not license arbitrary replacement in its general table cache.

[KOSaveStudy](../KOSaveStudy.lean) replays the same bytes with multiple hidden distributions and records success in [KOSave](Data/KOSave.csv). Reproduce with `lake exe KOSaveStudy | cmp - Research/Data/KOSave.csv`.

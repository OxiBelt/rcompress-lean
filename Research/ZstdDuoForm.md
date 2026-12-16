# A replacement theorem for complete compressed descriptions

[DescriptionMinimum](../RCompress/Formats/Zstd/Huffman/Alternating/DescriptionMinimum.lean) fixes the accuracy and signed normalized counts. The independent form allows any legal count spelling and two-state payload, together with their actual total, the one-byte length tag and the bound below 128. Count-run spellings and terminal choices stay free.

Pick a shortest count description and replace the dual payload by the proven shortest writer. Since the sum cannot grow, the tag still fits. This argument keeps legality and byte minimization coupled. Comparing only the update bits could miss an infeasible result.

[KMDescStudy](../KMDescStudy.lean) covers multiple lengths and single-symbol data, recording tagged sizes and rejection in [KMDesc](Data/KMDesc.csv). Reproduce with `lake exe KMDescStudy | cmp - Research/Data/KMDesc.csv`.

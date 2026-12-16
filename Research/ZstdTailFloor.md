# An unavoidable fee for any legal count tail

[PositiveMass](../RCompress/Formats/Zstd/Huffman/Reduction/PositiveMass.lean) inducts on the count grammar. Reserved values charge at least their fee at the smallest feasible remaining mass. Zero runs cannot lower the bound. Any positive value needs a real field and hence at least one bit when mass is available.

The strict increment matters because a later merge can make an earlier truncated field one bit longer. The proof applies to grammar witnesses even when a competing count description uses another spelling of the zeros.

[KOMassStudy](../KOMassStudy.lean) records extremal excess costs above the reservation fee in [KOMass](Data/KOMass.csv). Reproduce with `lake exe KOMassStudy | cmp - Research/Data/KOMass.csv`.

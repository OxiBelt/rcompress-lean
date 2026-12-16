# Fix the bytes before revealing the suffix

[PhysicalRegret](../RCompress/Formats/Zstd/Templates/Schedule/Robust/PhysicalRegret.lean) defines competition by a fixed block list and outgoing table. Each future may have its own fully informed suffix blocks. The class still fixes the intervening chunk boundaries, no match sequences, paired plan family, and frame header. Nonempty future input here means at least one following block. That block may represent zero bytes.

The lower bound projects just the suffix into the job grammar. The prefix charge is its actual physical byte length. A rival cannot improve its guarantee by claiming a different earlier table after seeing the continuation.

[KRPhysicalStudy](../KRPhysicalStudy.lean) checks the exact concatenation of fixed and conditionally chosen blocks against direct response rendering in [KRPhysical](Data/KRPhysical.csv). Reproduce with `lake exe KRPhysicalStudy | cmp - Research/Data/KRPhysical.csv`.

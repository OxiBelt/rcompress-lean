# Share one population across all 64 bindings

[ThresholdTables](../RCompress/Formats/Brotli/Reference/ThresholdTables.lean) builds binding pairs by actual word and recipe indices. Every pair selects word list zero. The first 63 choose recipe zero. The last chooses zero or one according to the variant. Selecting a second bank costs only the second bank itself since the pair already occupies two bytes.

The capacity sum is logical. A future implementation can share immutable resolved tables by index. Expanding all bindings into separate copies of 32,768 words would squander the distinction between storage and address space.

[LVFilesStudy](../LVFilesStudy.lean) records the checks in [LVFiles](Data/LVFiles.csv). Reproduce with `lake exe LVFilesStudy | cmp - Research/Data/LVFiles.csv`.

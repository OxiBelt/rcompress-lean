# Account for one retained table per active family

[SharedSavings](../RCompress/Formats/Shared/Search/Share/SharedSavings.lean) counts only classes choosing a projected index with a positive projected extent. A family with zero clients pays no setup. The result holds for actual entry counts or logical string bytes. It also applies to projecting rows if those are charged once per active table.

The saving formula compares identical path selections with and without projection sharing. It excludes metadata, allocator overhead, rank tables, temporary lists and per-class closures. A table with exactly one client has zero sharing benefit.

[LYPriceStudy](../Experiments/LYPriceStudy.lean) records the checks in [LYPrice](Data/LYPrice.csv). Reproduce with `lake exe BrotliSharingStudy LYPrice | cmp - Research/Data/LYPrice.csv`.

# A sharp fourteen bytes per internal boundary

[HorizonPrice](../RCompress/Formats/Zstd/Templates/Schedule/HorizonPrice.lean) applies the boundary inequality at the first cut, then the induction hypothesis using the real exit state. The last batch introduces no cut. Local plain fallback holds for every predecessor, so it also adds across batches.

For body costs O for the fixed-partition optimum and P for raw or RLE, the operative upper bound is min(P,O+14 max(b−1,0)). This is an additive guarantee and may be loose compared with P for very small blocks. All variants share the same frame header.

[KQJoinStudy](../KQJoinStudy.lean) retains both saturating and zero-loss cases across six workloads in [KQJoin](Data/KQJoin.csv). Reproduce with `lake exe KQJoinStudy | cmp - Research/Data/KQJoin.csv`.

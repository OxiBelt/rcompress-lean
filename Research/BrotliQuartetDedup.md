# Counting signatures by adjacent comparisons

[SortedTileKeys](../RCompress/Formats/Brotli/Segmentation/SortedTileKeys.lean) changes the certification algorithm. Removing duplicates by rescanning a growing prefix can require quadratic equality tests, especially when most signatures are distinct. Sorting once exposes all duplicates as adjacent equal runs. A linear pass then keeps a representative of each run. For a sorted input the pass yields a list without repetitions. The proof derives a permutation against independent duplicate removal, so either route gives the same cardinality.

The new order can change the assigned numerical ranks. Always build a forward rank table and its inverse from the same order. No stable order is needed for the count itself.

[MFSortStudy](../Experiments/MFSortStudy.lean) compares both input directions and the direct support on 625 exits, masks and complete keys in [MFSort](Data/MFSort.csv). This is a table construction algorithm with no per-byte decoder charge. Reproduce with `lake exe BrotliTilesStudy MFSort | cmp - Research/Data/MFSort.csv`.

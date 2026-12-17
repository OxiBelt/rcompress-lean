# Sparse minimum positions with exact keys

[SparseRanks](../RCompress/Formats/Shared/Search/SparseRanks.lean) records a smaller value on reinsertion. The existing map is folded left so the output depends only on the minima. The lookup proof relies on lawful equality and uses the full key. Checking the digest alone would lose that guarantee.

Later comparisons count logical lookups, updates and occupied keys. Real byte comparisons, collision chains, table growth and allocation remain unpriced. The single-bucket experiment in [LWSparse](Data/LWSparse.csv) from [LWSparseStudy](../Experiments/LWSparseStudy.lean) checks semantics under collisions without making a timing claim. Reproduce with `lake exe BrotliSearchStudy LWSparse | cmp - Research/Data/LWSparse.csv`.

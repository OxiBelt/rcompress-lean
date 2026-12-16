# Actual chunks meet the amortized ceiling at every cut count

[ExactExpansion](../RCompress/Formats/Zstd/Templates/Schedule/Robust/ExactExpansion.lean) handles zero cuts with a single empty chunk. For positive c, issue the initial purchase, repeat the [two-batch cycle](ZstdStorageCycle.md) floor((c−1)/2) times, then append one or two neutral batches. This places the finality indication on a neutral block. Each cycle adds exactly three excess bytes.

The construction uses variable-sized batches and fixed prescribed chunks. It proves tightness on that domain. A regular-width partition or a smaller premium limit can restrict the set of attainable inputs.

[KRAttainStudy](../KRAttainStudy.lean) records the plain and emitted sizes including the common six-byte header in [KRAttain](Data/KRAttain.csv). Reproduce with `lake exe KRAttainStudy | cmp - Research/Data/KRAttain.csv`.

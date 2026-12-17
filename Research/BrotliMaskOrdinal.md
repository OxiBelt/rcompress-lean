# A bijection for supplied masks

[OrdinalBijection](../RCompress/Formats/Brotli/Snapshots/OrdinalBijection.lean) first validates a proposed pair. On success, construct a byte witness and run the source-directed ranker. Every witness of the same pair produces the same rank, since duplicate-free indexing permits only one occurrence. Inversion supplies the converse direction for arbitrary index inputs.

This interface enables testing and recoding already computed flags. A caller that still has the bytes can rank directly and skip witness construction. Neither operation claims to reconstruct the original bytes from an ordinal. Packet readers must check the enclosing width separately.

[MJTotalStudy](../Experiments/MJTotalStudy.lean) walks all raw bit patterns for both channels at every physical arrival in [MJTotal](Data/MJTotal.csv). A separate set tracks codes already returned. Each success is compared both with the interval inverse and the materialized language oracle. Reproduce with `lake exe MaskRankStudy MJTotal | cmp - Research/Data/MJTotal.csv`.

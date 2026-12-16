# What is established for the compact header

[FullCompare](../RCompress/Formats/Zstd/Huffman/Reduction/FullCompare.lean) separates the proved full oracle, the cheap eight-table writer and the power-only benchmark. The full oracle is optimal under the complete fixed-book grammar. The compact writer has a proved cap and an unconditional advantage over the [power baseline](ZstdPowerOptimal.md). Matching the unrestricted minimum at all positions follows from the [ten lower tests](ZstdEightEndpoints.md) if supplied as a proof.

The price equality observed in compiled Lean does not make headers interchangeable in tests that require identical bytes. Check the recovered widths, depth, residual suffix and price, while preserving a deterministic policy for reproducible streams.

[KOResultStudy](../KOResultStudy.lean) records equality of strings independently of equality of lengths in [KOResult](Data/KOResult.csv). Reproduce with `lake exe KOResultStudy | cmp - Research/Data/KOResult.csv`.

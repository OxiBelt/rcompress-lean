# Compose independent address checkpoints

The [verified numbering](ContainerPrefixMinimum.md) stores
the first gap digit in the lowest radix position. For two
adjacent groups A and B, at radix k, the combined record has

    length = length(A) + length(B)
    value = value(A) + k^length(A) × value(B).

[OffsetBatch](../RCompress/Formats/Container/OffsetBatch.lean)
proves that the combined value stays below k to the power of
the combined length. The scalar number agrees with the
product numbering, joining the two codes gives the code of
the concatenated digits, and arbitrary lists of blocks fold
to the code of the flattened list. Every in-range block has
a representing vector for positive k. This surjectivity
extends associativity to all in-range blocks.

## Word-sized transfers

For k = 2^r the multiplication becomes a shift by r times
the left length. If the combined bit count fits the register,
the unsigned result is the mathematical rank. A separate
lemma establishes modular correctness when the operands are
truncated to the chosen word width. If the shift would reach
or exceed the word size, return the left value without
executing the shift. Under the fit condition no significant
right digit remains. Do not use a shift operation with
masked counts without that guard.

Blocks require their lengths or an external fixed schedule.
For other radices the power must be known or computed.
Eighteen radix-eleven digits fit one 64-bit word, while
nineteen do not. The unbounded arithmetic uses larger
naturals as the history grows. Associativity permits balanced
ordered composition, with constant arithmetic operations per
join once powers are available. Multiprecision operations
are not constant-time word operations.

[LBatchStudy](../LBatchStudy.lean) checks every cut in
16 deterministic vectors at each combination of nine radices
and twelve lengths. All 40,608 trials recombined the code
including extra empty blocks. The 13,440 applicable 64-bit
tests compared the register operation to the complete
numbering. Replay [the table](Data/LBatch.csv) with
`lake exe LBatchStudy | cmp - Research/Data/LBatch.csv`.

# Substituting paired reads under sequence decoding

[BlockDecode](../RCompress/Formats/Zstd/Templates/BlockDecode.lean) changes the compressed branch by reading the literal pool with the specialized parser. Sequence-section parsing and indexed execution receive exactly the same pool, entropy state and unread suffix as before. Ordinary blocks keep the existing plain decoder and pass through the prior state.

Induction through the block sequence preserves output concatenation, the remaining budget and retention of at most the window plus one in history. The proof covers arbitrary incoming entropy tables and histories. It does not require the paired writer to have produced the block.

[KPBlockStudy](../KPBlockStudy.lean) records compressed block counts and whether an installed tree remains in [KPBlock](Data/KPBlock.csv). Reproduce with `lake exe KPBlockStudy | cmp - Research/Data/KPBlock.csv`.

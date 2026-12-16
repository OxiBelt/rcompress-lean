# Counting down to the next coded block

[BlockGrammar](../RCompress/Formats/Zstd/Templates/Schedule/BlockGrammar.lean) starts a counter at the block count. At each step compare the next mark with count−1. A hit consumes the mark and a miss keeps the old origin. The last flag comes directly from whether there is a following chunk. The counter only decides mark placement.

The shape proof requires lengths and a nonempty sequence, independently of whether a log makes semantic sense. Even a mismatched table might produce a structurally valid block whose literals are wrong. The semantic proof therefore needs the route witness.

[KQShapeStudy](../KQShapeStudy.lean) checks the physical block parser on complete bodies of one through 100 blocks in [KQShape](Data/KQShape.csv). Reproduce with `lake exe KQShapeStudy | cmp - Research/Data/KQShape.csv`.

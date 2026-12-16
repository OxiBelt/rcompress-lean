# Why the physical byte is x plus sixteen times y

[PairPacking](../RCompress/Formats/Zstd/Huffman/Pairs/PairPacking.lean) proves that the finish operation on the two high-first ordinals y then x has physical bytes [x+16y,1]. This follows from reversing the stream and then packing low bits first. Recoding each ordinal independently in the wrong order changes the answer.

Keep the last byte even when the literal count is even. For odd lengths its high nibble must be 1 and the low nibble is data. A packed implementation can split adjacent codes with a mask and a shift. It still needs an explicit last-byte path.

[KLPackStudy](../KLPackStudy.lean) preserves every forward-order disagreement in [KLPack](Data/KLPack.csv). Reproduce with `lake exe KLPackStudy | cmp - Research/Data/KLPack.csv`.

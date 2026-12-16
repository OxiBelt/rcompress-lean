# Writing all four lanes from predicted extents

[LaneEncoder](../RCompress/Formats/Zstd/Huffman/Pairs/LaneEncoder.lean) cuts three c-symbol slices and uses the remainder as the fourth. Each slice independently places its end marker. This matters at n = 6 and n = 9. A zero-symbol lane still emits 0x01.

A port may reserve the jump fields and all four output regions before launching separate writers. Predicted lengths eliminate the need for one lane to report its result before another can start. Actual parallel gain depends on memory placement and scheduling. The proof covers neither a concurrent allocator nor a thread pool.

[KLSplitStudy](../KLSplitStudy.lean) checks exact bytes, all jumps and generic decoding in [KLSplit](Data/KLSplit.csv). Reproduce with `lake exe KLSplitStudy | cmp - Research/Data/KLSplit.csv`.

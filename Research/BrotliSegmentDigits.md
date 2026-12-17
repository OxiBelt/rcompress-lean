# Encode a transition function in radix order

[TransitionDigits](../RCompress/Formats/Brotli/Segmentation/TransitionDigits.lean) places the outcome for incoming counter zero in the least significant digit and proceeds in increasing incoming order. With four counters the 256 possible functions fit exactly one octet. Three counters admit 27 arbitrary functions and need five fixed bits.

These counts concern all tables before removing unreachable ones. Packed Shift queries can use two-bit extraction. The radix-three form can use a small decode table or arithmetic. Table lookup cost and processor-specific lane instructions are separate considerations.

[MBPackStudy](../Experiments/MBPackStudy.lean) records the checks in [MBPack](Data/MBPack.csv). Reproduce with `lake exe BrotliCountersStudy MBPack | cmp - Research/Data/MBPack.csv`.

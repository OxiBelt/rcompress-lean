# Reach the key bound from any nonempty base

[CheckpointSharp](../RCompress/Algorithms/Checkpoint/CheckpointSharp.lean) chooses distance d equal to the available old width. Direct reads cover the final min(m,d) positions in the backwards address space. The retained suffix contributes at least min(d−m,r−m) additional positions at the other end with saturating subtraction. These disjoint ranges attain the upper bound. The statement assumes positive distance and copy length. No literal-only fallback is needed for this construction.

[NFSharpStudy](../Experiments/NFSharpStudy.lean) includes non-power-of-two bases and distance-limited and input-limited cases in [NFSharp](Data/NFSharp.csv). Lengths range from 3 to 258. The result concerns legal LZ commands. Specific encoders may decline to emit such a command for price or profile reasons. Reproduce with `lake exe CheckpointKeysStudy NFSharp | cmp - Research/Data/NFSharp.csv`.

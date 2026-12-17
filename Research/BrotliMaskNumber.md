# Ranking from the original bytes

[MaskRank](../RCompress/Formats/Brotli/Snapshots/MaskRank.lean) reads a byte, computes its clipped child and adds the weights of earlier siblings. It then recurses on the suffix. Computing the length once and passing the remaining count avoids repeated length traversals. A port may accumulate the lower endpoints iteratively. The proof uses sound table entries for the remaining suffixes.

Only the mask pair survives this operation. Two different source words can receive the same number. Preserve the original payload for actual word edits. A decoder also needs the length, starting state and transition order. The algorithm uses a bounded set of at most five transitions at each byte.

[MJCodeStudy](../Experiments/MJCodeStudy.lean) performs a direct search in the duplicate-free oracle for every canonical input in [MJCode](Data/MJCode.csv). It also requires that the largest attainable index has no unused predecessors. Reproduce with `lake exe MaskRankStudy MJCode | cmp - Research/Data/MJCode.csv`.

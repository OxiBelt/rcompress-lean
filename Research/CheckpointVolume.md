# Bound the key by the larger observation

[PositionCap](../RCompress/Algorithms/Checkpoint/PositionCap.lean) first enumerates all read intervals without set insertion. Each interval length is at most the command output length, and membership coincides with touching the old history. The distinct addresses cannot outnumber these visits. The residual portion has at most max(0,r−m) entries. Their sum is bounded by max(r,m). The oldest address and available length independently cap the union.

[NFCountStudy](../Experiments/NFCountStudy.lean) uses saturated initial windows and a copy at maximum distance, with the empty trace at zero output. [NFCount](Data/NFCount.csv) distinguishes visits, unique addresses, suffix bytes and the actual union. This counts information symbols, leaving the cost of any particular set implementation separate. Reproduce with `lake exe CheckpointKeysStudy NFCount | cmp - Research/Data/NFCount.csv`.

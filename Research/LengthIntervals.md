# Enumerate histories of several lengths without aliases

[LengthInterval](../RCompress/Algorithms/Checkpoint/Variable/LengthInterval.lean) starts the numbering at the minimum feasible length s. For length n add the sum of 256^j for j from s through n−1 to the little-endian value. The interval therefore has 256^n positions independently of the values of all shorter strings. A high zero byte has a different rank from an absent byte.

[NGOffsetStudy](../Experiments/NGOffsetStudy.lean) checks both edges through 31 bytes in [NGOffset](Data/NGOffset.csv). Ranking is an arithmetic specification of the number of distinguishable states. Repeated powers and arbitrary-precision arithmetic are not intended as the low-latency implementation. Reproduce with `lake exe VariableSuccessStudy NGOffset | cmp - Research/Data/NGOffset.csv`.

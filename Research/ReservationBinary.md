# Exact depth at the doubling budgets

[BinaryPredecessor](../RCompress/Algorithms/Reservation/BinaryPredecessor.lean) specializes the two inverse divisions to factors 2, 3 and 4. Writing j for the parent, j+1 = floor((v+1)/2) when v > 0. The integer logarithm falls by exactly one until shifted capacity one, which represents the empty path. This makes the lower bound on event count an exact expression.

[NODoubleStudy](../Experiments/NODoubleStudy.lean) checks complete small depth ranges and selected boundaries through depth 127 in [NODouble](Data/NODouble.csv). The low and high endpoints of depth k are 2^k−1 and 2^(k+1)−2. A fixed-width evaluator must handle v+1 overflowing at its largest input. Reproduce with `lake exe GrowthBinaryStudy NODouble | cmp - Research/Data/NODouble.csv`.

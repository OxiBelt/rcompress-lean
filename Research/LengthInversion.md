# Recover length before the byte payload

[LengthInverse](../RCompress/Algorithms/Checkpoint/Variable/LengthInverse.lean) tests the endpoint of the previous interval. An index below it continues the search among shorter lengths. Otherwise subtract that endpoint and unpack precisely the current length in little-endian order. Structural recursion on the length gap proves termination. With the interval starts recomputed at each recursive level this reference can revisit many powers. A direct byte representation follows later.

[NGInvertStudy](../Experiments/NGInvertStudy.lean) includes zero-length strings, exact single-length sets and intervals through length sixteen. The endpoints of all subintervals receive additional checks outside the sampled counts in [NGInvert](Data/NGInvert.csv). An index must be below the stated capacity to use the inverse theorem. Reproduce with `lake exe VariableSuccessStudy NGInvert | cmp - Research/Data/NGInvert.csv`.

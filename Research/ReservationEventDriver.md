# Refine a validation-first loop to the simple pump

[GrowthLoop](../RCompress/Algorithms/Reservation/GrowthLoop.lean) implements recursion over committed motions. The liveness proofs are erased. Equality with the simple driver covers partial input, invalid fill and insufficient credit as well as success. The alternate implementation never supplies an extra speculative commit when the unchanged pump would pause.

[OBFastStudy](../Experiments/OBFastStudy.lean) tests a complete echo, its truncation, an extra byte, a literal stream and invalid fill in [OBFast](Data/OBFast.csv). The name of the fast path describes its intended execution order. Its native performance is an open question. Reproduce with `lake exe GrowthMeterStudy OBFast | cmp - Research/Data/OBFast.csv`.

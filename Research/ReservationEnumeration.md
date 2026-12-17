# Enumerate every reservation path

[CompleteOracle](../RCompress/Algorithms/Reservation/CompleteOracle.lean) chooses an arbitrary subset of the positive capacities strictly below v and appends v chronologically. At each optional position it emits both the schedules omitting the position and those using it. This derivation covers arbitrary nonuniform schedules as well as geometric policies.

[NLTripleStudy](../Experiments/NLTripleStudy.lean) checks the shape invariant and exact candidate counts in [NLTriple](Data/NLTriple.csv). The list generator is deliberately exponential. Production-sized ceilings should use a verified efficient refinement. Reproduce with `lake exe ReservationLimitsStudy NLTriple | cmp - Research/Data/NLTriple.csv`.

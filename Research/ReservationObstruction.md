# A finite adversary for every rational factor below four

[FiniteObstruction](../RCompress/Algorithms/Reservation/FiniteObstruction.lean) uses the last available demand to bound dS by rv. This bounds the integral growth certificate by 8r for positive final capacities. Substitution gives an explicit finite impossible target. The argument even allows choosing a different monotone budget and a different schedule for each ceiling while retaining the same traffic restriction.

[NLLowerStudy](../Experiments/NLLowerStudy.lean) checks the equivalent base-two expression in [NLLower](Data/NLLower.csv). The obstruction is very conservative. A particular codec's finite legal windows need not contain it. Use the finite optimization problem for their actual tradeoffs. Reproduce with `lake exe ReservationGrowthStudy NLLower | cmp - Research/Data/NLLower.csv`.

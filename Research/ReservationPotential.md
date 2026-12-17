# A sub-four allowance forces a rising potential

[BudgetPotential](../RCompress/Algorithms/Reservation/BudgetPotential.lean) writes S for already charged work and y for the next capacity. Since r ≤ 4d−1 and d(S+y) ≤ r(x+1), it follows that 2d(S+y)+x ≤ 8dx when x ≥ 8d. Multiply by S+y, use 4Sy ≤ (S+y)² and discard a nonnegative term. The result is 8d S y + x y ≤ 8d(S+y)x. Dividing only for explanation gives the potential rise. The proof uses exact natural arithmetic.

This is an independent derivation of the deterministic [online bidding bound](https://www.cs.ucr.edu/~neal/Chrobak08Online.pdf) in the decoder model. [NLPotentialStudy](../Experiments/NLPotentialStudy.lean) samples first, middle and last feasible next capacities in [NLPotential](Data/NLPotential.csv). No empirical asymptotic conclusion is required. Reproduce with `lake exe ReservationGrowthStudy NLPotential | cmp - Research/Data/NLPotential.csv`.

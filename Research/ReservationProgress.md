# A positive potential increment under constrained memory

[LimitedPotential](../RCompress/Algorithms/Reservation/LimitedPotential.lean) uses (S+y)d ≤ r(x+1), multiplied by d(y−x), together with the scaled quadratic gap. Since y ≤ 3x the terms from the two additive slacks cost at most 6rdx. At x ≥ 12rd this is at most x²/2. Another application of y ≤ 3x converts the remaining term to at least xy/6. Lean checks the computation without division.

[NMProgressStudy](../Experiments/NMProgressStudy.lean) evaluates actual admitted extensions, including values just above and below the cumulative allowance in [NMProgress](Data/NMProgress.csv). The measured ratio increments are floored after multiplication by 6d². These arithmetic controls make no runtime prediction. Reproduce with `lake exe ReservationJointStudy NMProgress | cmp - Research/Data/NMProgress.csv`.

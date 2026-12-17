# An unavoidable last-allocation cost

[RegretLower](../RCompress/Algorithms/Reservation/RegretLower.lean) compares the actual charge at demand j+1 with the offline bill F(j+1). The chosen prefix must have paid at least F(j), so the excess at that demand is at least v−(F(j+1)−F(j)). Apply the [increment bound](ReservationIncrement.md) and monotonicity of depth. The proof includes nonoptimal earlier allocations and does not assume that the final event causes the largest excess.

[NTLowerStudy](../Experiments/NTLowerStudy.lean) compares the last event and the maximum over 40,003 stops in [NTLower](Data/NTLower.csv). Exactly 21 histories in these controls attain the overall lower bound. Attainment in this sample does not settle the general case. Reproduce with `lake exe GrowthLevelsStudy NTLower | cmp - Research/Data/NTLower.csv`.

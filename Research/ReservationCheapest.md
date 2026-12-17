# The cheapest minimax witness

[MaximalPolicy](../RCompress/Algorithms/Reservation/MaximalPolicy.lean) revisits the final predecessor j. If j < E(k) then the first demand j+1 is still at depth at most k. The [last-step inequality](ReservationLower.md) would then require v ≤ v−(k+1)+k, impossible since v ≥ k+1. Thus j ≥ E(k). By the monotone price lower bound the cheapest possible prefix is the optimal one at E(k). The [construction](ReservationAchieve.md) attains it.

[NTMaxStudy](../Experiments/NTMaxStudy.lean) compares all 3,262 legal doubling histories through ceiling fourteen in [NTMax](Data/NTMax.csv). Of 21 histories attaining minimum regret exactly one per positive ceiling also attained the least terminal bill. The theorem does not impose any further tie-breaking convention. Reproduce with `lake exe GrowthLevelsStudy NTMax | cmp - Research/Data/NTMax.csv`.

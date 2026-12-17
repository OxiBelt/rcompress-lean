# Attaining the minimax bound

[ExtendRecord](../RCompress/Algorithms/Reservation/ExtendRecord.lean) appends v to the optimal history at E(k). Its last step is permissible because the prefix can reach E(k+1). The earlier part already has excess at most E(k)−k, no greater than the desired value. At and after first demand E(k)+1 the [record price increase](ReservationPriceRecord.md) just proved pays for k+1 units of the final cost. This yields the upper bound and also closes the induction for the next endpoint. The [lower bound](ReservationLower.md) matches it.

[NTStretchStudy](../Experiments/NTStretchStudy.lean) computes the earlier worst cost once per level and tests the last charge at every target in [NTStretch](Data/NTStretch.csv). This saves repeated enumeration while retaining a check of local validity for every resulting history. Reproduce with `lake exe GrowthLevelsStudy NTStretch | cmp - Research/Data/NTStretch.csv`.

# The largest-step rule under a proved contract

[OnlineGrowth](../RCompress/Algorithms/Reservation/OnlineGrowth.lean) shows that at an endpoint E(k), the prefix is already optimal for that endpoint. The [local reach hypothesis](ReservationShape.md) therefore makes the exact next maximum E(k+1). If it covers the requested target, clipping gives the [closed optimum](ReservationOptimum.md). Otherwise a full step advances to the next endpoint. Fuel equal to the remaining distance always suffices.

[NTGreedyStudy](../Experiments/NTGreedyStudy.lean) runs six integer profiles through 512 in [NTGreedy](Data/NTGreedy.csv). The binary policy matches all queries for the three applicable doubling settings. Other controls can use a different growth shape or fail the local hypotheses. Agreement on these settings does not remove the conditions from the theorem. Reproduce with `lake exe GrowthDirectStudy NTGreedy | cmp - Research/Data/NTGreedy.csv`.

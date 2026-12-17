# Optimal histories from inverse edges

[ParentLevels](../RCompress/Algorithms/Reservation/ParentLevels.lean) prepends v to the optimal history ending at P(v) for positive v and uses an empty history at zero. Since any feasible earlier parent would violate the reach bound, the [earliest extension proof](ReservationEarliest.md) applies. A second induction shows that length L(v) cannot decrease with v.

[NTDepthStudy](../Experiments/NTDepthStudy.lean) compares the chains with the dynamic program in [NTDepth](Data/NTDepth.csv), including 44 small checks against enumeration. For constant increments m the chosen budgets allow n+m−1 held slots, 2n+m transient slots and (n+m)² writes. These examples exercise linear depths as well as multiplicative growth. Reproduce with `lake exe GrowthLevelsStudy NTDepth | cmp - Research/Data/NTDepth.csv`.

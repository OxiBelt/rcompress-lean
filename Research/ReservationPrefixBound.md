# Why the last allocation is decisive

[PrefixControl](../RCompress/Algorithms/Reservation/PrefixControl.lean) applies the [jump inequality](ReservationImages.md) D(x) ≤ D(P(x))+1. By induction the prefix at P(x) is already within P(x)+1−D(P(x)). This is at most x+1−D(x). For the last charge compare with the offline optimum at P(x)+1. All subsequent offline prices are no smaller. Thus every demand meets the claimed bound.

[NUCostStudy](../Experiments/NUCostStudy.lean) measures the slack of this inequality on several geometries in [NUCost](Data/NUCost.csv). The bound is attained in 868 of the 1,028 profiles. It provides a sufficient earlier allowance, even where the actual earlier worst cost is smaller. Reproduce with `lake exe GrowthJumpsStudy NUCost | cmp - Research/Data/NUCost.csv`.

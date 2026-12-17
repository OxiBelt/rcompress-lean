# Two objectives minimized at once

[LeastGrowth](../RCompress/Algorithms/Reservation/LeastGrowth.lean) compares an arbitrary admissible final edge to the inverse parent at the desired target. Monotonicity of the [parent formula](ReservationContraction.md) and memory admissibility place the competing predecessor at least as high. Apply the same argument to the prefix and add one event. This length lower bound survives even if the inverse guess is itself too expensive. The joint minimum additionally requires validity.

[NOCountStudy](../Experiments/NOCountStudy.lean) reports 1,315 accepted inverse paths in [NOCount](Data/NOCount.csv). Among the admissible histories for those queries, 2,758 tied on event count and just 1,315 tied on both measures. A minimum event count by itself can leave a meaningful range of write totals. Reproduce with `lake exe GrowthInverseStudy NOCount | cmp - Research/Data/NOCount.csv`.

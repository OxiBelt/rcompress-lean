# A sharp three-byte false refusal

[FarthestFailure](../RCompress/Algorithms/Reservation/FarthestFailure.lean) uses a two-level allowance. The initial caps are two. From the second demand the capacities are three held, four transient and four cumulatively written. After choosing two, a new three-byte array would cost five in total. Choosing one first keeps that last operation within four. For ceilings zero through two all possible final paths can be discharged directly.

[NLCompareStudy](../Experiments/NLCompareStudy.lean) includes the two counterexamples, a doubling-compatible control and a single-step control in [NLCompare](Data/NLCompare.csv). The three-byte witness uses a fixed upper bound as well as a ratio-style starting allowance. The separate four-byte witness uses homogeneous ratios alone. Reproduce with `lake exe ReservationGrowthStudy NLCompare | cmp - Research/Data/NLCompare.csv`.

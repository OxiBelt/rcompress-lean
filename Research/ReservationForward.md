# Largest affordable next step

[LargestStep](../RCompress/Algorithms/Reservation/LargestStep.lean) computes the largest affordable next reservation, truncates it to the final target and repeats. A strict progress guard and fuel equal to the ceiling bound the search. The local feasibility relation proves soundness. When the full horizon is known, a numerically large step may create an expensive intermediate destination even if the subsequent edge succeeds.

[NLNegativeStudy](../Experiments/NLNegativeStudy.lean) compares the plan itself against the exact oracle in [NLNegative](Data/NLNegative.csv). Among these half-unit ratio tests the heuristic never misses a feasible request. Retaining that observation separately matters. A larger class of monotone budgets admits an explicit false refusal. Reproduce with `lake exe ReservationGrowthStudy NLNegative | cmp - Research/Data/NLNegative.csv`.

# Bound capacity by the number of large extensions

[ExpansionCount](../RCompress/Algorithms/Reservation/ExpansionCount.lean) resets the index while the previous capacity is below 8d. The next destination plus one never exceeds four times the previous capacity plus one, so the initial portion ends below 32d. Each subsequent step increments the index. The potential theorem pays for that increment using the normalized total work.

[NLIndexStudy](../Experiments/NLIndexStudy.lean) tracks both certificates along prefixes of the largest-step path in [NLIndex](Data/NLIndex.csv). These samples illustrate the inequalities. The theorem allows any schedule satisfying the budget, including those chosen with foreknowledge of the ceiling. Reproduce with `lake exe ReservationGrowthStudy NLIndex | cmp - Research/Data/NLIndex.csv`.

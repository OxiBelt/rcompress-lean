# A resource floor before the next append

[FrontierBound](../RCompress/Algorithms/Reservation/FrontierBound.lean) associates the installed cost set with its word count and highest price. All previous probes and every candidate scan for the next extension fit this price. Exhaustion reaches the high price. A successful extension at y adds a cost S+y, whose word requirement is floor((S+y)/64)+1. The proof of strict price order shows the requirement cannot decrease.

[NQBoundStudy](../Experiments/NQBoundStudy.lean) counts appended words including all gap zeros in [NQBound](Data/NQBound.csv). Crossing the boundary of a long price gap can require many more than one new word. Never rely on a check for a single extra word before the append. Reproduce with `lake exe GrowthAdmissionStudy NQBound | cmp - Research/Data/NQBound.csv`.

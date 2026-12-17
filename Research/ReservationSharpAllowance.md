# A sharp search bound independent of the write limit

[RegretUpper](../RCompress/Algorithms/Reservation/RegretUpper.lean) studies an optimal final edge from j to y. The prefix is itself optimal. Before this edge use induction. At a later demand n the decoder has paid F(j)+y while the competitor must pay at least F(j)+n−j. The excess is at most y−1 since n ≥ j+1. Thus max(0,v−1) is a valid upper bound for every monotone budget admitting the target.

To force equality, cap all three quantities at the constant v. Any precursor to the last allocation must have capacity zero because of the peak constraint. The first demand then pays v and its offline optimum pays one.

[NSHighStudy](../Experiments/NSHighStudy.lean) covers fifteen positive ceilings through 131,072 in [NSHigh](Data/NSHigh.csv). Forced unit growth gives the opposite limit. Every prefix is already optimal, even when its absolute price is enormous. Never interpret an additive excess score alone as a bound on absolute work. Reproduce with `lake exe GrowthRegretStudy NSHigh | cmp - Research/Data/NSHigh.csv`.

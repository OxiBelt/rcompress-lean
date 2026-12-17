# One price lookup per allocation

[DemandRegret](../RCompress/Algorithms/Reservation/DemandRegret.lean) exploits the constant paid bill between replacements and the nondecreasing benchmark. On a jump from x to y, update the cumulative bill and compare with F(x+1). Every later demand before the next jump has the same bill and no smaller F. A recursive pair evaluator computes both sum and maximum with one benchmark lookup per event. For very long paths a port can consume chronological events iteratively with three scalar accumulators.

[NSPriceStudy](../Experiments/NSPriceStudy.lean) compares every event-based answer with independent exhaustive stopping in [NSPrice](Data/NSPrice.csv). These counts exclude constructing the reference curve. They quantify only the work needed to score a given path with that curve available. Reproduce with `lake exe GrowthMinimaxStudy NSPrice | cmp - Research/Data/NSPrice.csv`.

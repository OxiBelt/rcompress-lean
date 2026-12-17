# Search between the last refusal and the first acceptance

[ThresholdSearch](../RCompress/Algorithms/Reservation/ThresholdSearch.lean) keeps the lower end and span of a closed interval. All smaller values have failed and the upper end is certified. Probe the lower midpoint, retaining it as the new high on success or removing it and everything below it on failure. The induction assumes span < 2^k with k units of fuel. The high endpoint need not be tested. A singleton makes no call.

[NSBinaryStudy](../Experiments/NSBinaryStudy.lean) uses shifted synthetic intervals in [NSBinary](Data/NSBinary.csv) to separate search correctness from any allocation rule. A 32,768-value interval uses exactly fifteen decisions for each possible threshold. Probe charges vary with the midpoint. No uniform query-cost assumption enters the correctness proof. Reproduce with `lake exe GrowthRegretStudy NSBinary | cmp - Research/Data/NSBinary.csv`.

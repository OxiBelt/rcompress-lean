# When clipping preserves an optimal solution

[StablePrefix](../RCompress/Algorithms/Reservation/StablePrefix.lean) locates the unique reservation covering the shorter demand in the optimal path. Every earlier part is itself optimal at its own endpoint. Matching the optimal parent at the new demand therefore matches the entire history, and the converse follows from uniqueness. The extra bill is at least the difference between the retained and optimal parents by strict price growth.

[NNChangeStudy](../Experiments/NNChangeStudy.lean) checks all 150,484 selected stopping lengths in [NNChange](Data/NNChange.csv). At 32,768 under factors 2, 3, 4 the largest excess is 16,383 slots. Clipping permits shrinking the final reservation retroactively. A live decoder that already allocated all those slots cannot claim even that saving. Distinguish changing an offline request from adapting an active decoder. Reproduce with `lake exe GrowthRecoveryStudy NNChange | cmp - Research/Data/NNChange.csv`.

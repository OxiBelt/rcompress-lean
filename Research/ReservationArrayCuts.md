# Observable equality across batch splits

[BatchCommit](../RCompress/Algorithms/Reservation/BatchCommit.lean) exposes the fused commit as an array operation. A successful commit appends its array to the represented history. A second call therefore sees the correct input even when a new ring has just been allocated. Associativity of chronological byte concatenation and [uniqueness of the control state](ReservationRemaining.md) imply the result.

[NXPushStudy](../Experiments/NXPushStudy.lean) checks empty pieces and every binary split of the selected byte arrays in [NXPush](Data/NXPush.csv). The 98,336 distance observations cover the most recent byte, middle positions and the history limit. These queries are cross-checks of the universally quantified result. Reproduce with `lake exe GrowthCommitStudy NXPush | cmp - Research/Data/NXPush.csv`.

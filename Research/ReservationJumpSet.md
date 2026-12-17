# All capacities with a large jump

[JumpImages](../RCompress/Algorithms/Reservation/JumpImages.lean) iterates the [one-step price recurrence](ReservationImages.md). A value x in the image of H^k has D(x) = k+D(P^k(x)). Conversely every jump of at least k+1 must pass back through k successive real image points. The [composed inverse](ReservationIterate.md) identifies the unique starting capacity. This formulation removes any need to precompute a list of all price records.

[NURecordStudy](../Experiments/NURecordStudy.lean) compares direct price subtraction with the image test for every x through 1,023 at seventeen thresholds in [NURecord](Data/NURecord.csv). A missing first index uses 1,024 as the sentinel. Counts include k = 0, which accepts all capacities. Reproduce with `lake exe GrowthJumpsStudy NURecord | cmp - Research/Data/NURecord.csv`.

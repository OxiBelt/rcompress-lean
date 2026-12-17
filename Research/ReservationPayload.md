# Independent scheduled expansion

[ScheduledExpansion](../RCompress/Algorithms/Reservation/ScheduledExpansion.lean) starts with the [addressable suffix](ReservationSeedOnce.md), applies [the partitioner](ReservationTokenGroups.md) and executes [the grouped reader](ReservationInterior.md). Its proof reduces the full procedure to the scalar token feeder. A second theorem identifies the positive result with the independent byte equations for the complete expansion.

[NYExpandStudy](../Experiments/NYExpandStudy.lean) holds tokens and history fixed when comparing strategy and grouping changes in [NYExpand](Data/NYExpand.csv). The option API reports a refusal for either class of failure. To retain the fault category, use the underlying packet interface. Reproduce with `lake exe ScheduledRawStudy NYExpand | cmp - Research/Data/NYExpand.csv`.

# Index each event in a constrained policy

[IndexedPolicy](../RCompress/Algorithms/Reservation/IndexedPolicy.lean) takes the [selected parent](ReservationBudgetIndex.md) j. Below its own depth, index the earlier policy with the [offline chronological operation](ReservationEvent.md). At the next index return v when positive. Beyond that point return no event. A nested option distinguishes a failed policy request from a completed policy with no further event.

[NVPathStudy](../Experiments/NVPathStudy.lean) tests all valid indices plus three beyond each selected depth in [NVPath](Data/NVPath.csv). A port can cache j and its bit length with the current event counter. This uses constant scalar state for a fixed word width. Capacity arithmetic and the allocation request must remain checked. Reproduce with `lake exe GrowthWeightsStudy NVPath | cmp - Research/Data/NVPath.csv`.

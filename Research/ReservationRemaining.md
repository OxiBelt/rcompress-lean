# A controller uniquely determined by demand

[PendingHistory](../RCompress/Algorithms/Reservation/PendingHistory.lean) filters the newest-first plan for entries strictly above the held size, obtaining exactly the reverse of the pending queue. Together with [the invoice equation](ReservationControl.md) this gives uniqueness. The same state remains ready for all increasing demands up to its held size. No mutable queue reconstruction is needed at runtime.

[NXPendingStudy](../Experiments/NXPendingStudy.lean) compares the filtered and incrementally maintained states for all plans through twelve in [NXPending](Data/NXPending.csv). This is a state law about the controller. The actual cyclic data may have different physical orientations after a fused commit. Reproduce with `lake exe GrowthCommitStudy NXPending | cmp - Research/Data/NXPending.csv`.

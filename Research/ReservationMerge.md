# One commit minimizes the modeled ring costs

[SplitCosts](../RCompress/Algorithms/Reservation/SplitCosts.lean) uses [pairwise write monotonicity](ReservationWriteFusion.md), the exact replacement charge and a maximum over the endpoint array lifetimes. Induction then removes cuts without increasing any of the three modeled ring costs. Empty delivery includes the initial resident capacity in the peak comparison. The proof fixes the starting history, plan and input data. It allows the joined packet to be available before committing.

[NXSplitStudy](../Experiments/NXSplitStudy.lean) compares all partitions of selected small arrays in [NXSplit](Data/NXSplit.csv). The last column reports the combined packet length. A merge that violates a delivery deadline or pending-output cap is outside the admissible choices of a real caller. The single-commit optimum is conditional on the stated resources. Reproduce with `lake exe GrowthTransferStudy NXSplit | cmp - Research/Data/NXSplit.csv`.

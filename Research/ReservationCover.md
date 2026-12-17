# Dominating every admissible history

[DominatingPolicy](../RCompress/Algorithms/Reservation/DominatingPolicy.lean) applies the [constrained minimum](ReservationSolveBoth.md) at the actual loss of a supplied history. The resulting schedule has no greater terminal price or loss. Its descriptor is on the frontier. Filtering records by a terminal budget therefore preserves feasibility of the original question, including zero.

[NUCoverStudy](../Experiments/NUCoverStudy.lean) enumerates every candidate at small doubling horizons through fourteen in [NUCover](Data/NUCover.csv). Each has at least one dominating record. A high-loss, high-write path may be improved by several frontier choices, which can favor different workload goals. Reproduce with `lake exe GrowthFrontierStudy NUCover | cmp - Research/Data/NUCover.csv`.

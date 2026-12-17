# A complete packed finite solver

[MarkedOptimum](../RCompress/Algorithms/Reservation/MarkedOptimum.lean) uses [complete loop agreement](ReservationPackedRun.md) to transfer the exact obstruction on failure. On success the [reconstruction theorem](ReservationPackedReplay.md) identifies the entire list. Reversing it for the newest-first specification gives equality with the complete oracle result, including the full sequence.

[NPSolveStudy](../Experiments/NPSolveStudy.lean) records 15,725 feasible requests including 2,016 empty histories and 16,531 impossible requests in [NPSolve](Data/NPSolve.csv). None of the proof statements assumes a rational budget, a particular upper growth factor or a specific word density. Exhaustion of physical memory is outside this mathematical option result. Reproduce with `lake exe GrowthRanksStudy NPSolve | cmp - Research/Data/NPSolve.csv`.

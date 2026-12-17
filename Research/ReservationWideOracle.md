# An exact word-based decoder for the price set

[ReconstructionLoads](../RCompress/Algorithms/Reservation/ReconstructionLoads.lean) initializes the [one-word cache](ReservationLatch.md) at F(v), then performs the [reverse traversal](ReservationWidePath.md). Exactly ceil(F(v)/64) words are read even though storage contains floor(F(v)/64)+1 words. If F(v) is a multiple of 64 the word containing the final marker is outside the reconstructed interval. At zero there is no load. For every positive event the number of additional count operations is at most one.

[NRTotalStudy](../Experiments/NRTotalStudy.lean) checked 7,299 successes and 9,981 refusals in [NRTotal](Data/NRTotal.csv). The successes required 393,682 scalar bit inspections or 10,959 word reads with 25,655 masked counts. The forward planner remains the same. These figures cover only the reverse phase. Reproduce with `lake exe GrowthWordsStudy NRTotal | cmp - Research/Data/NRTotal.csv`.

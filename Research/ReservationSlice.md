# One executable reverse transition

[ReverseSlice](../RCompress/Algorithms/Reservation/ReverseSlice.lean) fetches or reuses the [required word](ReservationLatch.md), chooses the [last legal fragment](ReservationFragments.md), shifts and masks its selected lanes, then updates the two counters. The proof records the lower residual endpoint, correct count addition, live-word condition, load invariant and exact decrement in the number of remaining fragments.

[NRStepStudy](../Experiments/NRStepStudy.lean) checks the equations against scalar counts for empty, all-set and varying patterns in [NRStep](Data/NRStep.csv). A step consumes between one and 64 bits. The count of set positions may be zero even when the fragment length is positive. Reproduce with `lake exe GrowthWordsStudy NRStep | cmp - Research/Data/NRStep.csv`.

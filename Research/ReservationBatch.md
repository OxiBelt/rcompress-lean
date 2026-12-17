# A complete reverse interval count

[MergedSlices](../RCompress/Algorithms/Reservation/MergedSlices.lean) chooses the exact number of intersected words as fuel for [the transition](ReservationSlice.md). Each iteration consumes one fuel unit and preserves the start of the remaining range. At zero the remaining bit range must be empty. The proof includes an arbitrary accumulator so that a caller can add the result to earlier work.

[NRRunStudy](../Experiments/NRRunStudy.lean) compares with the [scalar range definition](ReservationRankBits.md) in [NRRun](Data/NRRun.csv). These controls initialize each standalone query with a fresh cache, including empty queries. Initial partial-word loads explain why the reported load count may exceed the number of counts. A continuous reverse chain only initializes once. Reproduce with `lake exe GrowthWordsStudy NRRun | cmp - Research/Data/NRRun.csv`.

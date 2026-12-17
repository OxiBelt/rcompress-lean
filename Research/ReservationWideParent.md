# Implicit parents from word operations

[WideLink](../RCompress/Algorithms/Reservation/WideLink.lean) replaces the scalar rank difference by the [bounded word loop](ReservationBatch.md). It uses the same endpoints F(i) and F(i)−i. The proof transfers the precise parent index, price, cached value and counters. The current cost determines which part of the existing word can be reused at the next call.

[NRPrevStudy](../Experiments/NRPrevStudy.lean) compares every recovered parent with the dense solver in [NRPrev](Data/NRPrev.csv). At 32,768 and factors 3, 4, 4 the chain needs eleven links, 931 loads and 941 counts. The 59,524 scalar read count and these two word charges are separate quantities. Reproduce with `lake exe GrowthWordsStudy NRPrev | cmp - Research/Data/NRPrev.csv`.

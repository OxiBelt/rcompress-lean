# An implicit parent pointer in a monotone price sequence

[PricePointers](../RCompress/Algorithms/Reservation/PricePointers.lean) uses [strict growth](ReservationRows.md) to identify row order with price order. Removing the endpoint i from an optimal history leaves the unique optimal history at its parent j. Thus F(j) = F(i)−i. At zero both fields vanish. An optimal price is consequently a unique handle for a capacity. Arbitrary path costs with ties would invalidate the argument.

[NPPaidStudy](../Experiments/NPPaidStudy.lean) compares every prospective parent at each sampled row in [NPPaid](Data/NPPaid.csv). Exact price arithmetic is essential. A saturating counter or unchecked wraparound can introduce false aliases. A compact index must also recover j itself, since the next edge uses j+1 in the budget. Reproduce with `lake exe GrowthMarksStudy NPPaid | cmp - Research/Data/NPPaid.csv`.

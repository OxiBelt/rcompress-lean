# Exact prices without inverse chains

[LinearPrices](../RCompress/Algorithms/Reservation/LinearPrices.lean) takes the calculated parent j at each [retained index](ReservationMask.md) k. Writes are v+F(j) using the [binary price](ReservationPrice.md), and the actual worst excess is v−(k+1) because the final index of the group was retained. No event list is needed to calculate any coordinate. The zero ceiling gives the singleton (0,0,0).

[NVFinalStudy](../Experiments/NVFinalStudy.lean) compares with the general [descriptor implementation](ReservationDescriptor.md) in [NVFinal](Data/NVFinal.csv). Under constant-cost word shifts, integer logarithm and population count, one can produce all records in O(L+1) operations. Large integers make this a model assumption. Returning full histories still incurs their output size. Reproduce with `lake exe GrowthShiftStudy NVFinal | cmp - Research/Data/NVFinal.csv`.

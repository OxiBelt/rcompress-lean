# An exact correction by zero bits

[CarryDiscount](../RCompress/Formats/Brotli/Snapshots/Order/CarryDiscount.lean) sets q to floor(M/2^d). The count q+1 plus twice the next quotient equals twice q plus the indicator that bit d is zero. This follows directly from division by two. Summation cancels the intermediate quotients. The last shift gives zero beyond the represented digits.

Only significant bits count. Including leading zeros from a fixed storage word would introduce a fictitious discount. The proof applies without a fixed width and bounds the correction by the natural bit width of M.

[MSShiftStudy](../Experiments/MSShiftStudy.lean) cross-checks the exponent sum and independently counts set positions, verifying that the two digit populations partition the chosen width. See [MSShift](Data/MSShift.csv). Reproduce with `lake exe RangeCountsStudy MSShift | cmp - Research/Data/MSShift.csv`.

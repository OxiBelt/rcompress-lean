# A recurrence just for rejected ranks

[EdgeRejection](../RCompress/Formats/Brotli/Snapshots/EdgeRejection.lean) follows the final child at each step and adds the number of skipped siblings. For a sound table the total sublanguage size equals the sum of the intervals. Once an ordinal is at least that sum, subtracting all earlier weights leaves a value at least as large as the last child's size. The proof handles a single interval and the zero-length terminal case.

A caller comparing the cost of early rejection with the deferred path can use this failed-input recurrence and price successful inputs independently. The operation count is independent of the magnitude of the excess. Arithmetic on very large natural numbers has its own bit complexity.

[MJRejectStudy](../Experiments/MJRejectStudy.lean) compares the recurrence with complete traversal of three illegal indices per length and state. The next-branches column in [MJReject](Data/MJReject.csv) uses the current length as the suffix of the next decision. Reproduce with `lake exe MaskCostStudy MJReject | cmp - Research/Data/MJReject.csv`.

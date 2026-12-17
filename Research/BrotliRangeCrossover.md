# A sharp eighteen-position threshold

[TransferThreshold](../RCompress/Formats/Brotli/Snapshots/Order/TransferThreshold.lean) proves the large case from the upper bound on requests, using bit width at most M and logarithm strictly below M for positive M. For M ≥ 3, L is at least 8M+1. Substitution into the integer traffic inequality gives strict improvement. Kernel reduction of the 25 smaller lengths completes the argument.

For L = 17 the direct and rolling counts are both 34. At 18 they are 36 and 35. With memory pressure or a higher tariff on table writes, the nominal 18-entry boundary need not apply. This result is exact for the chosen events and does not measure processing time.

[MSCrossStudy](../Experiments/MSCrossStudy.lean) checks all supported lengths using the divisor and zero-bit identity and compares selected cases with direct load enumeration. [MSCross](Data/MSCross.csv) gives nonnegative savings by bucket and separate tie counts. Reproduce with `lake exe RangeCostsStudy MSCross | cmp - Research/Data/MSCross.csv`.

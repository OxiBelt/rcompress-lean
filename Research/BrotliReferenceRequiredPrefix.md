# The smallest LZ prefix that can reach a wide address

[AddressThreshold](../RCompress/Formats/Brotli/Reference/AddressThreshold.lean) bounds the zero-based static index by the sum of the capacities after context selection. That selection is a permutation, preserving the aggregate. Sixty-four maximal capacities sum to 534,773,760. Subtracting this from the first extended-only address leaves the exact prefix floor.

The second implication uses the gap of 32,768 per deficient member. The proof uses 2,300,000 as a convenient case split. Larger prefixes already rule out the shortest candidate by size.

[LVReachStudy](../LVReachStudy.lean) records the checks in [LVReach](Data/LVReach.csv). Reproduce with `lake exe LVReachStudy | cmp - Research/Data/LVReach.csv`.

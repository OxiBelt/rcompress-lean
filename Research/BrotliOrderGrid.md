# A complete optimizer indexed by subset

[SubsetOrders](../RCompress/Formats/Brotli/Snapshots/Order/SubsetOrders.lean) fills the array from mask zero through 2ⁿ−1. For every active label, clear its bit and read the already completed cell. An extensional read theorem identifies each stored result with the value computed when only earlier indices were present. Strong induction transfers the single-step proof to every cell. Reverse the selected witness once at the end.

The executable tests all n bit positions when decoding a subset. The number of candidate moves is smaller than this scan budget. A score function that searches all pages can still dominate setup even after the order search is reduced. Store these costs separately.

[MMGridStudy](../Experiments/MMGridStudy.lean) checks membership of the returned witness in the independent permutation list at every subset. It also compares the independent objective and maximum score in [MMGrid](Data/MMGrid.csv). Reproduce with `lake exe OrderGridStudy MMGrid | cmp - Research/Data/MMGrid.csv`.

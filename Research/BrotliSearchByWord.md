# Search by source word with a common rank directory

[WordDriven](../RCompress/Formats/Shared/Search/WordDriven.lean) fixes the radix at the original population W. For each base position i, query the compatible transform rank r and score i+Wr. The score is monotone in r for fixed i. Combining the per-word minima therefore returns the global minimum under the exact Produces relation.

The explicit product oracle uses the original action interpreter. The logical operations in [LWForward](Data/LWForward.csv) from [LWForwardStudy](../Experiments/LWForwardStudy.lean) differ in cost. One index query includes constraint construction while a direct pair evaluates one transform. Building and storing the rank directory is a separate expense. Reproduce with `lake exe BrotliSearchStudy LWForward | cmp - Research/Data/LWForward.csv`.

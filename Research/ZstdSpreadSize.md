# A kernel-checked catalogue of 23,821 methods

[CandidateCount](../RCompress/Formats/Zstd/Huffman/Reduction/CandidateCount.lean) deals explicitly with the discontinuity at ten. When all remaining mass can be reserved, the all-reserved choice needs no extra slot. Above ten, r = 10 needs another slot for the positive count and must be excluded. Summing these counts over the two legal head values reduces the large list length to small integer arithmetic checked by the kernel.

The reduction factor compares candidate counts before invalid singletons and unsupported inputs are filtered. It says nothing about relative execution time. A future implementation can build a small offline catalogue and keep only winning table identifiers at run time.

[KOBudgetStudy](../KOBudgetStudy.lean) compares the recurrence with actual reduced list lengths in [KOBudget](Data/KOBudget.csv). Reproduce with `lake exe KOBudgetStudy | cmp - Research/Data/KOBudget.csv`.

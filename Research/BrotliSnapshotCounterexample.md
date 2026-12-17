# An efficient one-slot choice that no linear price selects

[SnapshotGap](../RCompress/Formats/Brotli/Segmentation/SnapshotGap.lean) constructs a valid shared word list with four entries of length four. Issue two whole-word requests for index zero and four for index one. The first three bills have (slots, builds) equal to (0,6), (1,5) and (2,2). Later limits only add storage and setup. Limit one wins under a single-slot budget.

Let s price storage and u price construction. For the middle to tie or beat both endpoints would require s ≤ u and 3u ≤ s. With nonnegative prices this forces both to zero. The kernel proof quantifies over all nonnegative integer prices with positive sum. A separate trace makes four requests for index one alone. Builds rise from four to five at the first step, then fall to two. This rules out ending the scan on the first increase.

[MGHardStudy](../Experiments/MGHardStudy.lean) varies both multiplicities from 0 to 16 and tries all nonzero price pairs in the same square. Its finite results in [MGHard](Data/MGHard.csv) illustrate the distinction between a sampled price failure and the universal proof for the stated witness. Reproduce with `lake exe BrotliCapStudy MGHard | cmp - Research/Data/MGHard.csv`.

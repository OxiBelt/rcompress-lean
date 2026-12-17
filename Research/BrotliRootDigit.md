# Recovering price coordinates from a single weighted loss

[FifthDigit](../RCompress/Formats/Brotli/Snapshots/Order/FifthDigit.lean) turns the earlier scalar priorities into recoverable statistics. Let S = P+w and A = 5P+4w. Then A = 5S−w, with w between zero and four. Recover S by dividing A+4 by five, w by subtracting A from 5S and P by subtracting w from S. For B = 5P+w, ordinary quotient and remainder suffice.

The arithmetic uses one constant division in each case. With at most 4,095 prior groups the adjusted losses fit in 17 bits. When w = 5, (0,5) collides with (4,0) under A and with (1,0) under B. Preserve the support check even if a wider mask storage type becomes available.

[MTDigitStudy](../Experiments/MTDigitStudy.lean) checks every coordinate combination at several prior-width limits. [MTDigit](Data/MTDigit.csv) also includes widths five and six as negative controls. Reproduce with `lake exe RootChoiceStudy MTDigit | cmp - Research/Data/MTDigit.csv`.

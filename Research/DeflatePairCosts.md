# Bound every payload-optimal fallback by 100 bits

Let e = min(i,255 − i), d = max(0,max(i,255 − i) − 138),
and s = min(e,d). [PairCosts](../RCompress/Formats/Deflate/Coupled/PairCosts.lean) checks the real script price and
derives this ordered piecewise formula.

| First matching test | Total bits |
|---|---:|
| s = 0 | 92 |
| s = 1 | 96 |
| s = 2 or d ≤ 6 | 98 |
| s ≤ 10 | 99 |
| Otherwise | 100 |

The constant 73 added to the command price includes three
block bits, a 68-bit metadata prefix and two payload bits.
The previous-value case can replace a short zero command.
Its eligibility depends on d rather than just s.

[KCEveryStudy](../KCEveryStudy.lean) partitions the counts in [KCEvery](Data/KCEvery.csv) by the 12-byte region.
At this stage the formula describes the cost of a construction.
To prove optimality among all two-unit-leaf books one must still
bound all other possible width programs. Reproduce with `lake exe KCEveryStudy | cmp - Research/Data/KCEvery.csv`.

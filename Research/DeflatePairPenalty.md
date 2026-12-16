# Locate all 52 compulsory byte losses

[PairPenalty](../RCompress/Formats/Deflate/Coupled/PairPenalty.lean) compares the exact [restricted](DeflatePairMinimum.md)
and [unrestricted byte](DeflateByteOptimum.md) objectives.
A compulsory loss occurs precisely in the compact region
with slack strictly above one. This reduces to four intervals.

| First | Last | Values |
|---:|---:|---:|
| 2 | 14 | 13 |
| 103 | 115 | 13 |
| 140 | 152 | 13 |
| 241 | 253 | 13 |

For each value in the table, *every* complete payload-optimal
book and header loses at least one byte. The four-table
fallback loses exactly one. Conversely the fallback attains
the global byte minimum outside the table. Its bit price can
still differ. At 254 the selected writer uses 93 bits and
the two-bit-body writer 96.

[KCProfitStudy](../KCProfitStudy.lean) compares all 256 actual outputs in [KCProfit](Data/KCProfit.csv). This
example isolates a provable loss from optimizing the payload
first, even after exact header repair. For longer sources,
weigh the cost of a larger search against measured workload
benefits. No extrapolation of the fraction 52 / 256 is
justified. Reproduce with `lake exe KCProfitStudy | cmp - Research/Data/KCProfit.csv`.

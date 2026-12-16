# Six residual patterns below 100 bits

[ResidualBounds](../RCompress/Formats/Deflate/Coupled/ResidualBounds.lean) combines two gap bills with the two required direct
ones. The additive 74 bits consist of three framing bits,
at least 68 metadata bits, two payload bits and one bit for
the nonempty continuation after the end marker. The bill
adds command prices and three extra bits for every 17.

[KCProofPairStudy](../KCProofPairStudy.lean) enumerates legal depth assignments for a bounded
count grid. [KCProofPair](Data/KCProofPair.csv) retains the following affordable cases.

| R | L | Z | J | Minimum total |
|---:|---:|---:|---:|---:|
| 0 | 2 | 0 | 0 | 92 |
| 0 | 2 | 1 | 0 | 96 |
| 0 | 2 | 1 | 1 | 99 |
| 0 | 2 | 2 | 0 | 98 |
| 0 | 2 | 3 | 0 | 99 |
| 1 | 2 | 0 | 0 | 98 |

The proof independently obtains the bounds needed for
optimality with unbounded natural counts. A 16 requires
at least 98 bits. Without it, capacity beyond the long
commands is zero below 96 bits, at most one below 98,
at most two below 99 and at most ten below 100. Reproduce with `lake exe KCProofPairStudy | cmp - Research/Data/KCProofPair.csv`.

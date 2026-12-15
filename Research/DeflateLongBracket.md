# Two long-command counts and a sharp early exit

Take a zero run of length n. Let t count code 18 and
C be its price including seven extras. Only consider
it when enabled and n ≥ 11. Then 8 ≤ C ≤ 14. Write
n = 138q + h with 0 ≤ h < 138.

## Bracketing without a length cap

The ceiling count u = ceil(n/138) always suffices by
itself. The interval [11u,138u] contains n. The count
model reconstructs the extras without a greedy first
command trapping the final part.

[DirectDensity](../RCompress/Cost/DirectDensity.lean)
proves that every valid plan spends at least
d + 3r + 4s on all short commands, using the counts
from the [run model](DeflateRunCounts.md).
Their maximum coverage is d + 6r + 10s. Therefore if
they cost B bits,

```text
2n ≤ 5B + 276t
```

If t < q, these commands must cover at least 138(q−t)
positions. Their cost exceeds (u−t)C. If t ≥ u, the
long commands alone already cost at least uC.
[LongBracket](../RCompress/Algorithms/LongBracket.lean)
proves this for arbitrary n. Only the floor count q
can beat the all-long solution. When 18 is disabled,
w is positive or n < 11, only t = 0 is feasible.

## When to omit even the floor search

If h = 0 or 2h ≥ 5C, the all-long answer is certified.
There is a stronger cutoff from integrality.
For B ≤ 13 the maximum short coverage is 31. To
reach 31 requires three 17s and a direct zero,
priced before extras at one bit each. For any
numerical prices h ≥ 32 rules out improving uC.

[ResidualCut](../RCompress/Cost/ResidualCut.lean)
derives this last configuration. [TariffCut](../RCompress/Cost/TariffCut.lean)
uses prefix feasibility. One-bit leaves 0 and 17 leave
no room for active 18. Thus h ≥ 31 suffices for every
legal code-length alphabet with 18 enabled. This is an
optimal-price test. It can discard a different tied
encoding.

[ResidualLimit](../RCompress/Experiments/ResidualLimit.lean)
shows both thresholds are sharp, in either predecessor
state and for every q. Use fields [0,1,7,2,3,4,5,6,7].
At remainder 30 use q long commands and three short
zeros, saving two bits. At remainder 31, adding a direct
zero costs two bits and ties the all-long optimum.
Decreasing its width from two to one produces a
fictitious tariff with a one-bit saving at 31. It is
impossible to transmit that price assignment.

## Numerical grid

`lake exe DZLongStudy` tries prices 0 through 7 on
the short symbols, 1 through 7 on 18, both initial
states and every run length 11 through 318. It compares
the early-exit test with the exact [floor-count
search](DeflateFixedLong.md). The [separated group](Data/DZLong.csv)
excludes simultaneous unit prices on 0 and 17, without
assuming the other prices are jointly realizable.

| Prices | Problems | Pure long certified | Floor cheaper | Last loss |
|---|---:|---:|---:|---:|
| Separated | 2,173,248 | 1,696,464 | 211,053 | 30 |
| Both one | 34,496 | 26,832 | 6,596 | 31 |

Only when the cutoff fails need the writer compare
the floor assignment with the pure result. No run
array is needed to make the comparison. In bounded
arithmetic compute the ceiling from quotient and
nonzero remainder to avoid overflow of n+137.

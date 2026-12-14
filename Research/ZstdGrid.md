# Inverting the Zstandard window grid

## From semantic demand to a descriptor

Window demand is a lower bound measured in bytes. A multi-segment
frame can declare exactly the grid in
[RFC 8878 §3.1.1.1.2](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.1.2).
For index i, exponent e = i div 8 and mantissa m = i mod 8,
the declared window W(i) is `(8+m) × 2^(7+e)`.
Consecutive values differ by `2^(7+e)`, **including** the
last mantissa before a power of two. Index 255 declares
4,123,168,604,160 bytes. A single-segment declaration has
a separate rule tied to the exact content size.

[WindowGrid](../RCompress/Formats/Zstd/WindowGrid.lean)
derives a direct ceiling for demand n. For n ≤ 1024 choose
index zero. Otherwise compute

```text
x = n − 1
e = floor(log2 x) − 10
q = x div 2^(7+e)
index = 8e + (q − 8) + 1
```

The quotient is between 8 and 15. The preceding grid point
is at most x and the chosen one is strictly above x. Computing
the exponent from n instead of x needs a separate check at
every power of two. Do not narrow the index to a byte until
it is below 256. For bounded integer ports, precheck n against
the largest grid value before using any shift.

[GridCeiling](../RCompress/Formats/Zstd/GridCeiling.lean)
proves `index(n) ≤ i` iff `n ≤ W(i)`. Above 1024 the sharp
rounding bound is `8 W(index(n)) ≤ 9(n−1)`. Equality occurs
one byte after each power of two. An increment of n changes
the index exactly when demand was a grid point. This matters
for the [one-byte difference](ZstdNeed.md) between boundary
profiles. [GridRobust](../RCompress/Formats/Zstd/GridRobust.lean)
characterizes the cost of admitting both. Under
[RFC 9659 §3](https://www.rfc-editor.org/rfc/rfc9659#section-3)
the threshold is exactly code 104. Raising demand from
8,388,608 to 8,388,609 would require code 105 and 9,437,184
declared bytes. That is outside the HTTP encoder profile.

## Comparison model

[GridBranch](../RCompress/Cost/GridBranch.lean) proves equality
to a balanced binary tree. A range gate handles out-of-domain
demand, then eight binary decisions identify a constant answer.
A tree of arbitrary binary predicates whose leaves are fixed
results needs height at least nine when the cap admits the whole
grid. Demands at the first 257 distinct points of the extended
grid witness 256 successful indices and rejection. Fewer levels
cannot distinguish all of them. This lower bound does not apply
to arithmetic computation of the answer.

The direct formula uses one logarithm, a power-of-two quotient,
scalar arithmetic and range tests. A binary tree can instead
pay for comparisons and a linear scan can stop after an early
hit. There is no cycle conversion here. Constant work for
the formula presupposes fixed-width operations within their
verified ranges. Lean operates on arbitrary naturals.

## Measurements

Run `lake exe ZGridStudy` for the [boundary grid](Data/ZGrid.csv).
The test uses 1,288 demands at eight caps, including neighbors
of all descriptors, gaps and 64-bit endpoints. The oracle
searches all byte descriptors in increasing order, stopping
at the first acceptable one. All 10,304 results agree.
At the HTTP cap the scan visits 222,389 candidates, compared
with 11,552 binary tests. The tree is balanced for the full
domain, with no specialization to each smaller cap.

With the [projection corpus](ZstdProjection.md), run
`.lake/build/bin/ZGridStudy .research-cache/corpus/*.bin`
in a C-locale shell. The [rounded floors](Data/ZGridCorpus.csv)
use the larger of the two rule demands. No rule pair in this
corpus fell on opposite sides of a descriptor step. Of the
44 external frames, 11 would have smaller windows on the grid
and 33 larger. For example `alice29.txt` at level 3 admits a
semantic window of 151,257 but requires 163,840 on the grid
against an original single-segment 152,089. The eleven Lean
block-local windows all shrink on the grid, to an aggregate
44,800 versus 44,681 unrounded. These results compare possible
declarations without accounting for changing the header length
or the single-segment memory obligation.

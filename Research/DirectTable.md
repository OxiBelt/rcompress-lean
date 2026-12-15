# A shared backward table for joint parsing

## Reverse indexing

Store the end row at zero and push each earlier position in
turn. The key for position i is input.size−i, independent
of the current array length. When building position i every
legal edge to j>i reads a smaller index. `fetch_eq` in [DirectTable](../RCompress/Algorithms/Waves/DirectTable.lean)
uses the [horizon lemma](DirectRows.md) to prove equality
with the exact recursive row at every populated coordinate.
Terminal rows permit only the empty suffix. A preset history
sets the last requested position and is never parsed as output.

`answer` applies terminal pricing once and recovers witnesses.
`optimal` identifies efficient prices under the independently
specified graph domain. `oracle` connects this table to the
[four-way product](DirectOracle.md) and `replay_at` binds a
concrete selected parse back to the input. The table builds
exactly one row per requested input position plus the end row.
It can still hold many labels per row and recomputes graph
edges as specified by the source index.

## Controls

[PTableStudy](../PTableStudy.lean) uses four visit budgets and three direct widths with a
synthetic stateful tariff. On 60 short queries it compares
every surviving price to 62,600 independent outcomes and
checks recursive witness identity. The remaining 36 queries
include lengths 48, 72 and 128. There the test checks the
table and replay but skips product enumeration. The full
tables store 12,729 labels in aggregate with a maximum of 22
in one row. All 126 solutions replay. Reproduce [PTable](Data/PTable.csv) with
`lake exe PTableStudy | cmp - Research/Data/PTable.csv`. A zero in the short-reference column on a longer row
means enumeration was deliberately omitted.

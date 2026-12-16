# Choose a price layout by workload

[LearnedLayouts](../RCompress/Formats/Deflate/Learned/LearnedLayouts.lean) collects the three readers in one menu and uses the single
nibble operation for literal reads in each. Capture the reader once
per model and layout. The following counts are defined for L literal
queries and C copy queries.

| Layout | Array bytes | Byte probes | Arithmetic band calls | Extra charges at lookup |
|---|---:|---:|---:|---:|
| [Expanded](DeflateLearnedPacked.md) | 307 | L + 4C | C | 0 |
| [Paired](DeflateLearnedSymbols.md) | 165 | L + 4C | 2C | 0 |
| [Widths](DeflateLearnedNibbles.md) | 158 | L + 2C | 2C | 2C |

The counts model two byte requests per five-bit extraction including
a zero fallback, one per width, and two possible extra-field charges
for a width-based copy. Each band mapping is counted as a call
even when it takes a special branch. The model omits training,
allocation, setup, cache sharing and compiler optimizations. A byte
probe need not correspond to a separate instruction.

For C positive the expanded array saves band calls, the paired
one saves space at zero extra charges and the width array minimizes
bytes and probes. For C zero only the width array survives.
[JTablesStudy](../JTablesStudy.lean) checks the complete lists of quotes on six workloads at
three depths. Reproduce [JTables](Data/JTables.csv) with `lake exe JTablesStudy | cmp - Research/Data/JTables.csv`. The repeated source at
full depth gives 2,738 modeled byte probes for the first two layouts
and 1,378 for widths.

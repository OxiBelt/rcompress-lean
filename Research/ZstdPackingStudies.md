# Find actual parser states in byte columns

## Connect the columns to the parser

[PackingStudies](../RCompress/Formats/Zstd/Joint/PackingStudies.lean) uses the [source shape](ZstdLayoutFacts.md) to prove
eligibility of a viable state. For each complete plane
schedule, searching the [stored columns](ZstdKeySelect.md)
returns exactly the original position-equality indices.
No rank inversion is needed for the comparison. The column
store and the adjacent records each have five bytes per
entry. These theorems target the equality component only.
A price or decoder comparison still needs its own fields.

## Where ordering helps little

[ZColumnRowsStudy](../ZColumnRowsStudy.lean) builds every row for three actual inputs at width
four, depth three and allowance 24. It compares rank layouts
128 and 133. For each, it round-trips all 1,513 labels,
then queries the first, middle and last available indices
of each row, avoiding duplicate query positions. This is a
sample of successful lookups. It does not model a workload
dominated by misses.

At packet widths four and sixteen it prices all 120 orders.
All twelve frontiers have one price pair. For the constant
source, probes drop from 747 to 736 with no change in
batches. The other two sources tie the default order.
The short horizons never reach the second positive-distance
region, so the two layouts tie on this workload. Reproduce
[ZColumnRows](Data/ZColumnRows.csv) with `lake exe ZColumnRowsStudy | cmp - Research/Data/ZColumnRows.csv`.

The [greedy counterexample](ZstdKeyGreedy.md) justifies
keeping an exact control. These traces do not justify
spending the offline search cost for every parser invocation.
Long horizons, larger misses and changes of row distribution
are separate experimental questions.

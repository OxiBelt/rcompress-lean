# Bounding the work of interval filtering

## What to charge

For any assignment of nonnegative integer charges to the
elements of a pool, one insertion can add at most the new
charge. The pruning fold therefore cannot increase total
charge. In [SpanCost](../RCompress/Algorithms/Waves/SpanCost.lean) use the number of token lengths generated
by each match interval. The result bounds the expanded edge
count after [filtering](DirectSpanFilter.md). More generally,
one could charge all of the successor work attached to the
lengths in the interval under the same fixed table.

For a visit limit D, there are at most D admissible spans.
The single-pass insertion scheme uses at most D² directional
comparisons in total per position. Each admitted span has
positive lower length and upper length at most M, the
format's maximum match length. At most 1+D·M edges,
including the literal, can be generated.

## Workload accounting

[PSpanCostStudy](../PSpanCostStudy.lean) holds the successor rows fixed and computes how many
labels would be extended by the full and reduced edge lists.
This avoids attributing changes of downstream tie order to
the local test. Common indexing and table work is excluded.
The 64 workloads have 53,092 original and 37,880 retained edges.
There are 170,019 original and 119,578 retained extensions,
with 12,666 additional comparison charges.

At equal unit price per directional test and per extension
this gives 24 improvements, 12 losses and 28 ties. Reproduce
[PSpanCost](Data/PSpanCost.csv) with `lake exe PSpanCostStudy | cmp - Research/Data/PSpanCost.csv`. For other assumptions multiply columns four
and eight by their respective prices and compare the sum
against column seven at the extension price. This deliberately
leaves out memory effects, dispatch and instruction costs.

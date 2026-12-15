# Merge the two ordered Pareto selections

The [one-sided scan](ContainerTradeScan.md) assumes rising
queue cost and an appropriate orientation of the difference
between its two other costs. The queue objective reaches a
minimum near balanced weight. Visit each side from that
minimum outward.

On the earlier physical side, swap the file and availability
coordinates. On the later side, keep their original order.
For each scan the targets have nondecreasing queue, and the
opposite side now satisfies the external competitor condition.
A point from that opposite list can dominate a local survivor.
Do not concatenate two independently calculated local frontiers.

[TradeDuality](../RCompress/Formats/Container/TradeDuality.lean)
expresses the premises as `Separated`. Its `exact` theorem
rewrites both scans to their all-pairs filters. Exchanging the
first and third coordinates preserves dominance. A comparison
depends on the presence of a witness, so changing the order
of the competitor list is harmless. Reversing the late result
and appending the early result restores query order exactly.
`efficient` gives the attainable nondominance criterion and
`coverage` proves the survivors are an input sublist.

## Experiment

[TDualStudy](../TDualStudy.lean) exercises empty sides, repeated
scores, asymmetric lengths and equal directional differences.
All 59,211 targets across 1,071 examples agreed with a single
all-pairs filter. It retained 5,623 rows including 3,760 extra
ties, counted within each workload. Using only the two local
frontiers would retain 373 extra dominated rows. Replay
[the table](Data/TDual.csv) with
`lake exe TDualStudy | cmp - Research/Data/TDual.csv`.

The algorithm requires the three order premises. The tests
here synthesize costs that obey them. A file selector must
derive them from the actual inputs before relying on this
shortcut. Reversing a view does not require reversing the
underlying records in memory. A port can traverse each array
in either direction and retain the original query IDs.

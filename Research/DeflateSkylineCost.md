# Count the work and depth of the padded network

[SkylineCost](../RCompress/Formats/Deflate/Learned/SkylineCost.lean) specifies a structural cost recurrence. Every join charges
two comparisons to combine summaries and two to propagate child
boundaries. A populated leaf pays for clipping and both strict
tests. An empty leaf contributes no work. Each pair of independent
extrema is one abstract stage, with three stages budgeted at
leaf level. Induction proves the counts under the slot capacity
premise.

[JTotalStudy](../JTotalStudy.lean) reports the score of insertion pruning separately from
bank collisions, scalar work and tree work. Reproduce [JTotal](Data/JTotal.csv)
with `lake exe JTotalStudy | cmp - Research/Data/JTotal.csv`. A collision is one two-coordinate replacement test.
The scalar column budgets four comparisons per occupied slot.
A replacement test may itself inspect multiple fields. The
columns are not interchangeable instruction counts.

The span omits output compaction, table indexing, predicate
materialization, allocation and alignment. A smaller span can
coexist with more aggregate work. At width 16,385 the 27-point
extreme input has 702 insertion tests, zero collisions and 232
tree comparison units.

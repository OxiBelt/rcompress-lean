# Find a missing learned distance price

## Apply the prefix inequality

Select witnesses for each of six prices. They must be
different indices because a symbol has a single width
and extra charge. Apply the independent
[capacity lemma](../RCompress/Prefix/DualAlphabet.lean)
to those indices in the actual book.

By the [five-price bound](DeflateDistanceCapacity.md),
the first five entries consume the entire Kraft budget.
The sixth would consume at least one additional slot.
This contradicts feasibility. [DistanceHole](../RCompress/Formats/Deflate/Learned/DistanceHole.lean) makes the argument
on any book fitting the width and occupancy bounds.
Allowing missing codes or leaving capacity unused does
not avoid this restriction.

[JGapStudy](../JGapStudy.lean) trains books on eighteen synthetically generated
token histograms. Source histories are unnecessary for
this counting experiment. Empty distance alphabets
produce zero in the minimum and maximum columns.
Reproduce [JGap](Data/JGap.csv) with `lake exe JGapStudy | cmp - Research/Data/JGap.csv`. The theorem promises at
least one missing cost. Its location can change when
a tree is retrained.

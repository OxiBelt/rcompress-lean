# Bound the cost of pruning a filtered list

A shorter list need not yield cheaper insertion. Removing a
dominating blocker could force a scan of the rest. For a retained
candidate, [closure](LZDownwardSelection.md) preserves that blocker.
Every removed predecessor before it saves the unsuccessful forward
comparison and its reverse test.

[DownwardComparisons](../RCompress/Algorithms/Waves/DownwardComparisons.lean) counts one call at the first dominating entry and two at
each unsuccessful position. Apply the single-insertion inequality to
the filtered frontier of the remaining tail, using ordered equality
to recover that tail. A rejected candidate costs no comparisons.
Summing gives a non-increase theorem. With m candidates the usual
upper bound from two tests per predecessor is m(m−1).

[JLessStudy](../JLessStudy.lean) varies lengths through 128 and group counts through 127.
In the 128-item, 127-group example the cutoff three keeps 18 inputs,
moving from 16,003 to 306 tests. Cutoff seven costs the full 16,003.
Reproduce [JLess](Data/JLess.csv) with `lake exe JLessStudy | cmp - Research/Data/JLess.csv`. Comparison calls are unweighted and
filtering itself is excluded. Record both in a future cost model.

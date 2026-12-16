# Bound the extra issue cost of saving one bit

Suppose j issues can cover k+1 copies. Remove one copy
requirement. The start constraint falls by ten. The unavailable
lanes term falls by 9(w−1), at least 4w for w ≥ 2. The remaining
j−4 issues therefore meet both bounds for k. In the other direction,
adding ten issues to the earlier optimum always covers both
increments.

[LearnedRunGrowth](../RCompress/Formats/Deflate/Learned/LearnedRunGrowth.lean) turns these inequalities into the exact adjacent bounds
for [F(k,w)](DeflateLearnedRunFloor.md). It also proves the
scalar case by reduction to the output length and shows that
weak dominance of two efficient-price templates implies equal
copy counts when w ≥ 2.

[JLongGrowthStudy](../JLongGrowthStudy.lean) varies widths through 1,024 and records the smallest
and largest increases within each run. Reproduce [JLongGrowth](Data/JLongGrowth.csv) with
`lake exe JLongGrowthStudy | cmp - Research/Data/JLongGrowth.csv`. The statement applies to the specified period-one copy,
restricted age and alphabet.

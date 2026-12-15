# Remove the remaining boundary overlap

## One comparison per occupied short cell

The [initial array](DeflateJointBuckets.md) keeps one far
representative in addition to the short price classes.
If that cell is occupied, a short distance must be strictly
cheaper to justify keeping it. Compare its arithmetic extra
width to that of the far representative. Far capacity is
maximal, so a short option at equal or greater price is
redundant. All retained distances still come from the input.

`covered` and `all` in [JointOverlap](../RCompress/Formats/Deflate/JointOverlap.lean) supply replacements, including
the transitive case where the first bank candidate is also
discarded. `minimal` proves that comparable retained values
are equal. For two short distances this follows from fixed
price monotonicity and the common array index. A far distance
cannot be replaced by a shorter-capacity alternative. In the
remaining direction the explicit fee test prevents a retained
short value from being covered. `efficient` identifies the
exact price and capacity projection. Relating it to scheduling
again requires the saturation guard.

## Evidence

[FOverlapStudy](../FOverlapStudy.lean) uses 432 lists spanning sixteen widths and 27 lengths.
The 21,152 inputs yield 1,465 occupied cells. In 197 settings
the additional test removes an entry. All 1,268 surviving
pairs agree with a quadratic cost scan and the [exact match
filter](DirectMatchFilter.md). Reproduce [FOverlap](Data/FOverlap.csv) with `lake exe FOverlapStudy | cmp - Research/Data/FOverlap.csv`.
Keep the underlying bank intact between consecutive lengths.
The comparison is performed at emission time.

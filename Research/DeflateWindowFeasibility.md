# Reduce a block to its interval of eligible starts

[WindowFeasibility](../RCompress/Formats/Deflate/Coupled/WindowFeasibility.lean) initializes an interval at [0,241]. For each x, raise
its lower endpoint to at least max(0,x − 14) and lower its
upper endpoint to at most x. Represent an empty intersection
by a lower endpoint greater than the upper endpoint. A
nonempty source constrains the remaining width to at most 14
between endpoints, even when the interval has already failed.

The reduction examines the source once and keeps two bounded
indices. Compute intervals separately over chunks and take
the maximum lower endpoint and minimum upper endpoint.
The proof connects this merge to admission on the concatenation.
[KNBoundsStudy](../KNBoundsStudy.lean) reports the exhaustive extrema results in [KNBounds](Data/KNBounds.csv). Reproduce with `lake exe KNBoundsStudy | cmp - Research/Data/KNBounds.csv`.

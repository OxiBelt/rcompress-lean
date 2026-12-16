# Decide exactly when rounding displaces a winner

If a rounded competitor also used no more bits, it would have
dominated the original point before rounding. Thus it must use
strictly more bits. Monotonicity makes the rounded sizes equal.
Equal issue counts would make the two rounded prices identical,
so the competitor must improve issue count strictly. The
[seven-bit bound](DeflateLearnedSeven.md) supplies the numerical
limit. The reverse implication is immediate from strict dominance.

[LearnedByteChoices](../RCompress/Formats/Deflate/Learned/LearnedByteChoices.lean) proves both directions for any domain of the physical
single-book relation. It concerns loss of a price. Two paths
can share one surviving price while one representative disappears
during deterministic tie breaking.

[JByteCaseStudy](../JByteCaseStudy.lean) searches the full small physical products for a competing
price in the same bucket and compares this criterion with actual
rounded pruning. Reproduce [JByteCase](Data/JByteCase.csv) with `lake exe JByteCaseStudy | cmp - Research/Data/JByteCase.csv`. A port that selects
only the smallest bit estimate before considering execution can
therefore miss an alternative that costs no more output storage.

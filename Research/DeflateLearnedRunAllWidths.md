# Classify the complete run frontier at all widths

Every physical price fixes k through its bit length. The
[optimal placement](DeflateLearnedRunMinimum.md) covers all
other prices at that k. For w ≥ 2 the strict marginal cost
makes the eight possible minima pairwise incomparable. For
w = 1 the bit coordinate alone separates them.

[LearnedRunAllWidths](../RCompress/Formats/Deflate/Learned/LearnedRunAllWidths.lean) proves the two-way characterization against the independent
block and schedule relation. Every admissible pair has a
29-byte representation and the literal path minimizes direct
work. These facts establish a single efficient byte price even
when several paths have that price.

[JLongAllStudy](../JLongAllStudy.lean) compares the model with complete learned graph searches,
checking every predicted score and the projected output count.
Reproduce [JLongAll](Data/JLongAll.csv) with `lake exe JLongAllStudy | cmp - Research/Data/JLongAll.csv`. The construction demonstrates that
the maximum eight-point collapse persists well below a width
equal to the source length.

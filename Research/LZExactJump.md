# Recover the longest certified gap

A single power can leave an immediately skippable suffix of the
same gap. After accepting span a, shift the current live mask left
by a, subtract a from the cap and continue with the smaller powers.
The composition law in [ExactJump](../RCompress/Algorithms/Waves/ExactJump.lean) states that a+b is clear exactly when
the first a is clear and b is clear from that advanced state.

If a level fails, prefix closure excludes every longer feasible
jump in that range. If it succeeds, every longer competitor has
a residual that fits the remaining binary levels. Induction gives
an exact maximum. For a cap of at most 258 positions nine levels
are sufficient. No claim of maximality is made beyond the binary
range without another argument.

[JBinaryStudy](../JBinaryStudy.lean) checks both single-level and composed choices against an
explicit shift scan. Reproduce [JBinary](Data/JBinary.csv) with `lake exe JBinaryStudy | cmp - Research/Data/JBinary.csv`. This variant
inspects the entire ladder and updates working masks after successful
tests. The [first-hit variant](LZDyadicJump.md) may require fewer
operations on long gaps. Both need a fast ordinary path for a
current overlap.

# Protect the terminal row and certify final gaps

Time zero precedes initialization of the terminal row, so both a
zero bitmap and a zero-capacity ring require special care. Force
the first jump to zero. At time d greater than zero, include the
root itself in the remaining cap N+1−d.

[LearnedLast](../RCompress/Formats/Deflate/Learned/LearnedLast.lean) applies the [interval proof](DeflateLearnedSkipping.md)
up to the position immediately preceding the final update. If
the jump includes the root, the residual disjointness condition
proves that update empty. The proof never reads a nonexistent
post-root suffix, even if the ring has zero slots.

[JEndRunStudy](../JEndRunStudy.lean) initializes the actual terminal state for seventeen lengths,
seven books and four policies. It compares each declared full skip
with the non-jumping reference. Reproduce [JEndRun](Data/JEndRun.csv) with `lake exe JEndRunStudy | cmp - Research/Data/JEndRun.csv`. A
model admitting only length 258 disallows every positive input in
this test family, where the largest length is 32. Scalar advance
does not infer that entire gap in one decision.

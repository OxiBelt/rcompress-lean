# Bound the loss in direct issues

Every physical program produces one operation per output byte.
Each issue covers at least one operation and at most w.
Thus schedules lie between ⌈N/w⌉ and N issues. Subtraction
gives the loss ceiling, independently of graph depth and book.
[LearnedIssueGap](../RCompress/Formats/Deflate/Learned/LearnedIssueGap.lean) also derives the simpler bound N−1 for nonempty inputs
and certifies the [three-byte case](DeflateLearnedSeeded.md)
where that many additional issues are efficient before rounding.

[JGapBoundStudy](../JGapBoundStudy.lean) retains all legal schedules, including deliberately
inefficient partitions, on short seeded runs. Reproduce [JGapBound](Data/JGapBound.csv)
with `lake exe JGapBoundStudy | cmp - Research/Data/JGapBound.csv`. A large spread over all legal tasks alone would
say little about efficient solutions. The concrete witness
specifically certifies *both* endpoints on the bit frontier.

Issue width counts abstract lanes. The result leaves open the
physical implementation of dependencies and the cost of decoding
the underlying Huffman fields.

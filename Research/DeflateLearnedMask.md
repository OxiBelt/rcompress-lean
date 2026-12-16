# Intersect length support with live suffixes

[LearnedMask](../RCompress/Formats/Deflate/Learned/LearnedMask.lean) folds powers of two with bitwise OR, assigning size n to
bit n−1. Exact membership follows from the list of supported
sizes and positivity. A higher set bit would give a token larger
than the proved radius. Intersect this table mask with the
one-based suffix bitmap. An empty result rules out every possible
age in one test of the whole mask.

[JMaskingStudy](../JMaskingStudy.lean) uses one-hot values through bit 259 and 764 additional
shifted patterns, across six models and six caps. It compares the
test against scanning every feasible size. Reproduce [JMasking](Data/JMasking.csv) with
`lake exe JMaskingStudy | cmp - Research/Data/JMasking.csv`. At the broadest cap the dense book has overlap on 1,021 of
1,024 patterns. The sparse book with a literal and lengths from
two trained copy bands has just 78.

A nonzero intersection does not certify a source match. It merely
prevents this shortcut from ruling out the position. Check the
actual graph and symbol charges in that case. Wide masks may
require several machine operations.

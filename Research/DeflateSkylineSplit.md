# Pass boundaries through independent scan segments

A node stores the summary of a range and a function accepting a
left capacity maximum and right fee minimum. Its output is the
ordered list of survivors. An empty leaf contributes the neutral
summary and no distance. A populated leaf evaluates two strict
tests against its external bounds.

The join in [SkylineSplit](../RCompress/Formats/Deflate/Learned/SkylineSplit.lean) computes the [combined summary](DeflateSkylineAlgebra.md).
Once the two child summaries are available, each child receives
its own boundaries without requiring the output list of the other.
This supplies a parallel evaluation order. Concatenating the
two output lists uses the original left-to-right order.

[JJoinedStudy](../JJoinedStudy.lean) constructs subtrees with serial folds, joins them at
every cut and checks both summary and ordered output. Reproduce
[JJoined](Data/JJoined.csv) with `lake exe JJoinedStudy | cmp - Research/Data/JJoined.csv`. The execution environment evaluates Lean
functions. The independence argument describes the abstract data
dependencies of a possible port.

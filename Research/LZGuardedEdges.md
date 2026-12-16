# Check edge eligibility before visiting suffix rows

Suppressing every offer only after reading a suffix still walks
that suffix. When token eligibility is independent of the suffix
coding state, the test may precede the read.

[GuardedEdges](../RCompress/Algorithms/Waves/GuardedEdges.lean) proves this transformation on a single edge, then on the
ordered concatenation of all edge expansions. The result holds
for an arbitrary suffix lookup, including empty rows. It needs
no completeness or pricing assumption. The cost is the sum of
suffix row lengths over fitting edges with multiplicity. Filtering
can only remove nonnegative terms.

[JEdgeStudy](../JEdgeStudy.lean) fixes each lookup to the corresponding unguarded table so
the experiment isolates the change to the edge loop. The sparse
book skips three visits out of 24. The dense book has no reduction.
Reproduce [JEdge](Data/JEdge.csv) with `lake exe JEdgeStudy | cmp - Research/Data/JEdge.csv`. Each fitting edge needs a predicate
check unless the caller has already proved it eligible. A visit
represents one label, regardless of how many offers it produces.

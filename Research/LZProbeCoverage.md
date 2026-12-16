# Remove arbitrary repeated and redundant observations

Track the invariant that every unavailable key is constant across
the current input table. If all outputs agree, replace the subtree
by a leaf. If the old strategy queries an unavailable key, follow
its forced branch without spending new fuel. Otherwise split the
table by the queried key and remove it from the remaining list.
On both child tables the invariant holds again.

[ProbeCoverage](../RCompress/Algorithms/Waves/ProbeCoverage.lean) applies induction to the original tree. The new fuel only
needs to cover the remaining keys. A tree with many repeated
queries can be arbitrarily deeper than that fuel. The result is
one representative valid simultaneously on all inputs, which is
stronger than choosing a new representative for each sample.

[JCoverStudy](../JCoverStudy.lean) adds key prefixes to each baseline strategy and counts
generated trees whose paths fit inside the original observations.
A strict reduction means that at least one input loses an
unnecessary key. Reproduce [JCover](Data/JCover.csv) with `lake exe JCoverStudy | cmp - Research/Data/JCover.csv`. This proof uses
independent input access with no externally visible side effects.

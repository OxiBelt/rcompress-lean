# Enumerate every probe assignment once

Build a cube recursively from a list of coordinates. The empty
list yields the all-false map. At the next coordinate take copies
with its value false and true. [ProbeCube](../RCompress/Algorithms/Waves/ProbeCube.lean) proves by induction that a
captured assignment belongs to the cube and that every omitted
coordinate remains false.

This latter property makes each extension injective on the old
cube for a fresh coordinate. The two new halves are disjoint
because they disagree there. The shared key and all individual
keys occur once, so the final cube realizes each assignment once.
[Finite table correctness](LZProbeTrees.md) therefore establishes
unconditional correctness for the Boolean domain.

[JWorldStudy](../JWorldStudy.lean) converts the assignments to numbers independently, compares
the sorted results with the entire range and reconstructs each
Boolean map. Reproduce [JWorld](Data/JWorld.csv) with `lake exe JWorldStudy | cmp - Research/Data/JWorld.csv`. The checked-tree column
is zero for larger dimensions where only the input generator runs.

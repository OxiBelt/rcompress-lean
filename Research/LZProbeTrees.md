# Synthesize decisions from finite truth tables

Given a list of candidate assignments, stop immediately if all
their desired vectors agree. An empty branch has no output
obligation. Otherwise choose an available key, partition the
assignments by its value and synthesize the two children from
the remaining keys. Take all pairs of child trees. Insufficient
fuel yields no candidate at a nonconstant table.

[ProbeTrees](../RCompress/Algorithms/Waves/ProbeTrees.lean) proves correctness by induction on fuel. Each visited child
contains the current sample, and each leaf uses a representative
only after establishing equality of outputs on its table.
This stage leaves two obligations for a complete oracle, covering
the full input cube and showing that excluding repeated probes
never eliminates a better strategy.

[JProbeTreeStudy](../JProbeTreeStudy.lean) evaluates the resulting trees directly on the entire
numeric cube for zero to three edges and varying depths. Reproduce
[JProbeTree](Data/JProbeTree.csv) with `lake exe JProbeTreeStudy | cmp - Research/Data/JProbeTree.csv`. Branch products grow very quickly. This is
an exhaustive small-instance reference.

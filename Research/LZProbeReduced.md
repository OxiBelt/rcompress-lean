# Equate the reduced and full probe frontiers

Take a retained offer in the first frontier and cover it with
an offer in the second. Cover the second in the first. Pairwise
separation forces that last offer to equal the one we started
with. Antisymmetry then yields equal score pairs. Applying the
argument twice gives equality for the complete deterministic
domain, without requiring equal trees at tied scores.

[ProbeReduced](../RCompress/Algorithms/Waves/ProbeReduced.lean) counts short-circuiting preference calls using the original
insertion procedure. The bound follows from at most two tests
per predecessor. This comparison excludes generating the lists,
scoring the workloads, comparing keys and storing witnesses.

[JReducedStudy](../JReducedStudy.lean) compares the two solvers on seven distributions, including
empty data, with five price pairs and four dimensions. Reproduce
[JReduced](Data/JReduced.csv) with `lake exe JReducedStudy | cmp - Research/Data/JReduced.csv`. Numerical savings in dominance tests should
be read with their input dimensions. Even the smaller solver still
contains a factorial term.

# Realize both baseline orders as decision trees

[ProbeStrategies](../RCompress/Algorithms/Waves/ProbeStrategies.lean) realizes the [two passes](LZProbeRegret.md) within the
same decision model used for the lower bound. One begins with the
shared predicate and collects edge values only in its live branch.
The other collects all fees and conditionally checks occupancy.
The collector reads in the given order and supplies a Boolean map
with all unread keys false.

The trace identities ensure that the cost calculation charges
exactly the observations used by the executable tree. Causality
alone would not establish that a proposed procedure really
returns the requested vector.

[JStrategiesStudy](../JStrategiesStudy.lean) checks both trace identities and every output coordinate
through nine edges. Reproduce [JStrategies](Data/JStrategies.csv) with `lake exe JStrategiesStudy | cmp - Research/Data/JStrategies.csv`. The saved columns
count inputs on which at least one key is omitted. Uniform input
multiplicity here serves as a controlled distribution for comparing
orders.

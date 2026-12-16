# Check occupancy at the first positive fee

Walk the list of individual predicates until one succeeds. The
preceding entries are known failures. With no success, all
outputs are false. With a success, inspect the shared occupancy.
If it is false, stop. If it is true, remember the successful key
and collect every remaining edge.

[ProbeScan](../RCompress/Algorithms/Waves/ProbeScan.lean) proves the output at each coordinate, including the more
general case of partial key lists where unvisited coordinates
are zero. For a complete list this yields the same answer as the
original conjunction specification. Distinct edge orders can
produce different work on the same input.

[JFirstStudy](../JFirstStudy.lean) checks no repeated probes and compares the observed key
sets to the full-edge strategy through ten edges. Reproduce
[JFirst](Data/JFirst.csv) with `lake exe JFirstStudy | cmp - Research/Data/JFirst.csv`. The prefix rule can make extra decisions
compared with an occupancy-first test. Both candidates are
needed for general workload optimization.

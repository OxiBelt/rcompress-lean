# Price the least evidence in hindsight

Cache each distinct Boolean answer within the group. Use the
[certificate characterization](LZProbeCertificates.md) to compute
the optimum when the entire input is already known.

| Suffix occupancy | All edges false | Some edge true |
|---|---:|---:|
| False | min(H,nA) | H |
| True | nA | H+nA |

[ProbeMinimum](../RCompress/Algorithms/Waves/ProbeMinimum.lean) proves a lower bound for an arbitrary list of queried keys
and returns a certificate of that exact price. The table is a
hindsight benchmark. Selecting its cheapest witness can itself
require observing values outside that witness.

[JFloorStudy](../JFloorStudy.lean) enumerates all subsets, validates them and minimizes their
prices independently of the formula. Across seven price pairs the
study evaluates 154,812 successful certificates. Reproduce [JFloor](Data/JFloor.csv)
with `lake exe JFloorStudy | cmp - Research/Data/JFloor.csv`. H and A may be zero. A repeated charge in a port that
lacks caching would require its own accounting.

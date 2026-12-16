# Convert rank frontiers back into exact policies

Train ranks once on the order-sensitive samples and retain all
efficient orders. For each price pair, reconstruct scores using the
[fixed contribution](LZProbeWorkloads.md) from the original workload.
Then add the header strategy. The final pruning handles equalities
created by zero prices or a dominating residual peak.

[ProbeExecution](../RCompress/Algorithms/Waves/ProbeExecution.lean) proves that every exact competitor has a covering offer
from this short list. The proof uses the structural reduction to
two strategy forms, followed by monotonicity of the rank transfer.
The n+2 bound covers only these final candidates, including the
additional header strategy. It does not bound the offline search.

[JGridStudy](../JGridStudy.lean) varies missing data, mixtures, duplicates and fees through
ten edges. It compares every reconstructed score to the resulting
tree and checks against permutation enumeration through five
edges. Reproduce [JGrid](Data/JGrid.csv) with `lake exe JGridStudy | cmp - Research/Data/JGrid.csv`.

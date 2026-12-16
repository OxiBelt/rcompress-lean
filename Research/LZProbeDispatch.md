# Recover every efficient query price by subset search

[ProbeDispatch](../RCompress/Algorithms/Waves/ProbeDispatch.lean) composes [array correctness](LZProbeArray.md) with the
[score transfer](LZProbeExecution.md). The resulting tree list
is an exact Pareto frontier over all deterministic strategies.
Every workload has a candidate no worse in peak than the general
minimax bound. Equality is forced on the full cube. A narrower
workload can achieve a lower peak.

[JDispatchStudy](../JDispatchStudy.lean) uses full cubes through eight keys with six price settings
per size. It cross-checks the full tree library through three keys,
the fee permutation menu through five, and the actual output
vectors in every case. Reproduce [JDispatch](Data/JDispatch.csv) with `lake exe JDispatchStudy | cmp - Research/Data/JDispatch.csv`. With eight
edges, H = 9 and A = 1 the frontier is (8,502) and (9,10).

Use direct indexing as an offline training option for modest
dimensions. For large groups use the constant-time choice between
the two minimax orders or restrict the training dimension. Such a
restriction must be disclosed when claiming empirical optimality.

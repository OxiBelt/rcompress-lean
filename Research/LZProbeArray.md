# Build a direct array of rank frontiers

Scan masks from zero upward. At address m enumerate its present
keys, evaluate the pending sample count and merge the children
obtained by clearing those bits. [ProbeArray](../RCompress/Algorithms/Waves/ProbeArray.lean) proves the logical array
size after every append and shows that an in-range read retrieves
the exact value computed at that index. Use strong induction on m
with the [decreasing-address theorem](LZProbeAddress.md).
The last index solves the entire problem.

[JDirectStudy](../JDirectStudy.lean) checks realized order costs and local size bounds in every
tested dimension. It checks full ordered equality against the
list solver up to n = 10. Reproduce [JDirect](Data/JDirect.csv) with `lake exe JDirectStudy | cmp - Research/Data/JDirect.csv`. In the
13-key trade-off case, 53,248 address requests lift 58,368
candidates. The count depends on the widths of the child frontiers.

A future contiguous implementation can replace association search
with direct indexing at the cost of retaining older answer lists.
The model does not guarantee in-place growth or constant allocation
costs for persistent Lean arrays.

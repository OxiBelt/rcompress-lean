# Physical lookup laws inside the circular solver

## A checked interface for competing orders

[ContextSolver](../RCompress/Formats/Zstd/Joint/ContextSolver.lean) requires a transitive price comparison that extends exact
state comparison. It must imply the correct terminal inequality
and be preserved by every legal predecessor. Combining it with
the direct decoder continuation order yields the joint order.
The implementation tests the decoder first. Its independent
[price box](ZstdPriceMaxima.md) has the required
[transition proof](ZstdPriceDominance.md).

A bounded history changes the graph's legal window. The
integration transports the actual route to the original
window through the clipping theorem and recovers the price
invariant there. It does not identify the two limits. The
[filtered offers](ZstdResidualFilter.md) and circular row
retention remain in use. A zero issue width or oversized
source returns an empty list, outside the answer theorem.

## Product qualification

[ZSolverStudy](../ZSolverStudy.lean) covers all binary sources through length seven,
three issue widths and history caps zero, three and 131,071.
It checks the returned byte and issue sets against direct
enumeration of 315,771 labeled products. The 2,295 requests
yield 2,319 solutions. Every retained witness replays, with
the measured section price. None of the chosen witnesses
changes relative to compact equality pruning in this grid.
Reproduce [ZSolver](Data/ZSolver.csv) with `lake exe ZSolverStudy | cmp - Research/Data/ZSolver.csv`.

The answer proof allows a different minimizing witness when
prices tie. Search-depth coverage is conditional on the
admitted history bound. No cost improvement follows solely
from changing the preorder.

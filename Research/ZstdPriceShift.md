# Advance a key before evaluating a context

## Pay each rise once

Suppose the current header key represents count x through
horizon i. Advance it by d to horizon j with d+j ≤ i.
For r ≤ j, the deposit is F(x+d)−F(x) and the new rise
is F(x+d+r)−F(x+d). Their sum is F(x+d+r)−F(x). The
[transition law](ZstdResidualTransition.md) ensures that
the replacement key represents these fees even when
its stored representative differs from x.

[PriceShift](../RCompress/Formats/Zstd/Joint/PriceShift.lean) lifts this equality to both header indices and to
the complete ledger update. A prepended literal increments
the future total literal count and the pending count in
the original context. It also adds the same raw-literal
payment to each competing ledger. This common increment
preserves the class-penalized label inequality.

## Boundary tests

[ZShiftStudy](../ZShiftStudy.lean) spans 13,608 combinations of deposit and later
continuation, including 4,536 literal and 9,072 match
cases. The three counts zero, midpoint and endpoint per
horizon deliberately coincide on the smallest budgets.
Reproduce [ZShift](Data/ZShift.csv) with `lake exe ZShiftStudy | cmp - Research/Data/ZShift.csv`. This law requires aligned
keys and the minimum match length. Both will follow
from viable rows of the bounded parser.

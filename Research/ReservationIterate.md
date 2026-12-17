# Composing the two growth maps

[Adjoints](../RCompress/Algorithms/Reservation/Adjoints.lean) uses superscripts on H and P for repeated function application. The one-step inverse law lifts by induction. In particular H^k(0) is the [endpoint E(k)](ReservationEdge.md), and following k parent links lowers the depth by k down to zero. A fixed-width implementation can stop forward evaluation at a caller-supplied bound only if it still preserves the comparisons it needs.

[NUPowerStudy](../Experiments/NUPowerStudy.lean) tests four growth geometries and twelve iteration counts in [NUPower](Data/NUPower.csv). Values beyond the machine word range are arithmetic controls. No memory buffers of these capacities are constructed. Reproduce with `lake exe GrowthJumpsStudy NUPower | cmp - Research/Data/NUPower.csv`.

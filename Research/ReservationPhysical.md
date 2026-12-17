# Rational live and transient limits have strict reach

[PhysicalReach](../RCompress/Algorithms/Reservation/PhysicalReach.lean) uses H(x) = min(floor(h(x+1)/d), floor(p(x+1)/d)−x). Both memory tests hold exactly up to this endpoint. Increasing x by z raises the held allowance by at least z and the peak allowance by at least 2z. Hence H(x+z) ≥ H(x)+z. The [inverse formula](ReservationInverse.md) gives the parent satisfying the exact adjunction.

[NTScaleStudy](../Experiments/NTScaleStudy.lean) checks the endpoints and adjacent parent jumps in [NTScale](Data/NTScale.csv). Only the memory inequalities are used here. A cumulative budget may invalidate an otherwise valid memory edge. Reproduce with `lake exe GrowthDirectStudy NTScale | cmp - Research/Data/NTScale.csv`.

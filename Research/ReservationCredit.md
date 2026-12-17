# A scaled potential for cumulative work

[ScaledPotential](../RCompress/Algorithms/Reservation/ScaledPotential.lean) adds y(a−d) to the potential. The rounding inequality ax ≤ dy then gives (S+y)(a−d) ≤ ay. Multiplying by d and using dy ≤ a(x+1) gives a²(x+1) as the upper bound. Replacing a² by r(a−d) and cancelling the positive factor proves the required traffic constraint.

[NMInvariantStudy](../Experiments/NMInvariantStudy.lean) places the old bill at its mathematical limit even when such a bill might not be reachable by the concrete algorithm. [NMInvariant](Data/NMInvariant.csv) checks through old capacity 65,535. The invariant applies on full growth events. A clipped final destination needs only admissibility since there is no next allocation. Reproduce with `lake exe ReservationJointStudy NMInvariant | cmp - Research/Data/NMInvariant.csv`.

# A sufficient write budget for direct inversion

[InversePayment](../RCompress/Algorithms/Reservation/InversePayment.lean) takes a = min(h,p−d) > d. At the inverse predecessor x of y the [strict contraction](ReservationContraction.md) gives ax < yd. Adding (a−d)y to the prior bill bound proves the same invariant at y. For affordability, bound the destination by yd ≤ a(x+1)+d. Then

    (S+y)d(a−d) ≤ adx + (a(x+1)+d)(a−d)
                  = a²(x+1) − d².

When a² ≤ r(a−d), positive cancellation gives the required cumulative rate r/d at first demand x+1. This uses the effective memory factor without capping it at two.

[NOChargeStudy](../Experiments/NOChargeStudy.lean) records the smallest observed scaled slack by budget in [NOCharge](Data/NOCharge.csv). The exact arithmetic handles capacity rounding without an empirical safety margin. A fixed-width implementation needs adequate intermediate products or equivalent checked comparisons. Reproduce with `lake exe GrowthInverseStudy NOCharge | cmp - Research/Data/NOCharge.csv`.

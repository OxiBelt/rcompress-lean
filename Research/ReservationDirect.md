# When inversion alone suffices

[SafeInversion](../RCompress/Algorithms/Reservation/SafeInversion.lean) defines the direct guard by d < a and a² ≤ r(a−d) for a = min(h,p−d). Induct on the target and apply the [invoice lemma](ReservationInvoices.md) at each edge. The path is valid at every stopping length and simultaneously minimizes allocations and total writes for that terminal target. For a ≤ 2d the guard coincides with [uniform feasibility](ReservationExactCurve.md). For a > 2d the two tests can disagree.

[NOSafeStudy](../Experiments/NOSafeStudy.lean) tests 57,924 resulting plans in [NOSafe](Data/NOSafe.csv). The 2,653 feasible settings outside the guard require another decision for the specific ceiling. Do not allocate a linear fallback table before checking this arithmetic condition, particularly when only the symbolic profile window is known. Reproduce with `lake exe GrowthInverseStudy NOSafe | cmp - Research/Data/NOSafe.csv`.

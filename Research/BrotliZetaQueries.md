# Closed preflight for all active prefixes

[ActivationCount](../RCompress/Formats/Brotli/Snapshots/Order/ActivationCount.lean) takes a page requiring no labels. Its coverage predicate is always true, so its indicator of earning a reward counts active keys. The width decomposition already proved there is at most one contribution from a dyadic rank. Swapping rank and mask sums and applying the census gives the fast expression without a second activation proof.

With n ≤ 16 the possible terms have ranks 1, 2, 4 and 8. The strict test 2^d < n excludes the full set at a power-of-two alphabet. Including that rank would overcharge every direct solve and move the break-even boundary. The zero and one label cases have no useful active query.

[MOQueryStudy](../Experiments/MOQueryStudy.lean) records the enumerated count, compact calculation, recurrence steps and inactive slots in [MOQuery](Data/MOQuery.csv). Reproduce with `lake exe ZetaSetupStudy MOQuery | cmp - Research/Data/MOQuery.csv`.

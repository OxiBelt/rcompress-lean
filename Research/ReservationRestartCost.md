# A bounded optional retry

[GuardedChoice](../RCompress/Algorithms/Reservation/GuardedChoice.lean) uses the [static guarantee](ReservationSelectMarks.md) to establish the exact two-coordinate admission predicate. If [bounded planning](ReservationOutcomes.md) completes, keep its answer. If resources run out, an independently authorized dense fallback retains the global solver equality. The proof adds partial probes from the packed attempt to the dense bound. Actual bit probes remain charged to the supplied allowance.

[NQFallbackStudy](../Experiments/NQFallbackStudy.lean) records both components in [NQFallback](Data/NQFallback.csv). Across retries there were 41,200 extra predecessor probes before 1,016,118 dense probes. Repeated price work can be wasted. A caller with only a hard packed budget should keep the refusal instead of entering this branch. Reproduce with `lake exe GrowthAdmissionStudy NQFallback | cmp - Research/Data/NQFallback.csv`.

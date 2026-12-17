# Minimum excess at a fixed terminal budget

[ExactPolicySweep](../RCompress/Algorithms/Reservation/ExactPolicySweep.lean) filters the compact records by terminal writes and selects the least excess. It then [reconstructs just that choice](ReservationRetrieve.md). Every competitor is bounded by some filtered record by [coverage](ReservationCover.md). If another schedule matches its excess and costs less, efficiency would fail. The proof compares the result against all legal schedules.

[NUShortStudy](../Experiments/NUShortStudy.lean) checks the result against all 26,430 qualifying alternatives in [NUShort](Data/NUShort.csv). The reference implementation scans the filtered records linearly. An index exploiting increasing writes could instead select the last fitting row after a binary search, subject to a separate refinement proof. Reproduce with `lake exe GrowthFrontierStudy NUShort | cmp - Research/Data/NUShort.csv`.

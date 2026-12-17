# Jumping to a packet endpoint

[JumpControl](../RCompress/Algorithms/Reservation/JumpControl.lean) starts with the current held size and scans unissued capacities until the first that covers the target, or until none remain. Each recursion consumes one future entry. The [controller law](ReservationRemaining.md) permits jumping over all demands that require no new reservation. The retained bill still includes the nominal price of intermediate allocations even if they are never made.

[NXAdvanceStudy](../Experiments/NXAdvanceStudy.lean) checks all ordered source and target positions through the small controls in [NXAdvance](Data/NXAdvance.csv). Of the crossed reservations, 267,238 could have been omitted as intermediate physical arrays. The count aggregates overlapping hypothetical queries. It does not describe one particular stream. Reproduce with `lake exe GrowthCommitStudy NXAdvance | cmp - Research/Data/NXAdvance.csv`.

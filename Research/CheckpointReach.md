# Tighten the stopping point to the maximum actual distance

[ReachCeiling](../RCompress/Algorithms/Checkpoint/ReachCeiling.lean) reinterprets a legal trace under a narrower distance policy using its compositional maximum. No token becomes invalid because the new ceiling is attained from the same list. The visit list with multiplicity is independent of the stop policy once all later regions are empty. Both constructions therefore perform the same number of insertions and yield the same key order.

[NFReachStudy](../Experiments/NFReachStudy.lean) records both schedules in [NFReach](Data/NFReach.csv) across windows up to 32,768. This charge assumes a previously available maximum distance. If the parser does not expose that summary, count the extra work before choosing a schedule. Preserve the original window for legal validation and future output. Reproduce with `lake exe CheckpointScanStudy NFReach | cmp - Research/Data/NFReach.csv`.

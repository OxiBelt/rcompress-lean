# Locate the live allocation in a schedule

[GrowthPrefix](../RCompress/Algorithms/Reservation/GrowthPrefix.lean) represents past events newest first, matching the [schedule definition](ReservationSteps.md). The current event y covers demands strictly above its predecessor and at most y. At zero no allocation is active. The occupancy bound makes the zero-capacity case meaningful even if more output arrives later.

[NWPhaseStudy](../Experiments/NWPhaseStudy.lean) examines every cut of every schedule through eleven in [NWPhase](Data/NWPhase.csv). Each of the 22,529 schedule and demand pairs has exactly one active prefix in the enumeration. The proof identifies the selected prefix's bill independently of how it was found. Reproduce with `lake exe ReservedRingStudy NWPhase | cmp - Research/Data/NWPhase.csv`.

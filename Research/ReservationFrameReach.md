# Intersect backward reach with the frame budget

[ReachScheduled](../RCompress/Algorithms/Reservation/ReachScheduled.lean) bounds the maximum amount of prior output that a block can consult. At position h, retain at least the smaller of h and current context reach. The latter never exceeds its value at position zero. Also h cannot exceed the original frame allowance. These two inequalities prove that a ring scheduled to their minimum always has enough useful cells.

With strict distance and no dictionary the initial output ceiling is the predecessor of the window, saturating at zero. With inclusive distance or nonempty dictionary it is the window. Keep the original window when resolving dictionary indices, computing block limits and validating distances. Replacing those parameters by ring capacity would change semantics.

[NZRingStudy](../Experiments/NZRingStudy.lean) varies window, context, budget and prior length. [NZRing](Data/NZRing.csv) reports logical ceilings and occupancy. A ceiling reduction need not save that many physical cells on a short stream. Reproduce with `lake exe ScheduledFrameStudy NZRing | cmp - Research/Data/NZRing.csv`.

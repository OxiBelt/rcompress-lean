# History semantics with spare allocation

[ReserveHistory](../RCompress/Algorithms/Reservation/ReserveHistory.lean) requires the base ring to represent the mathematical history at its own allocated size. The [controller](ReservationControl.md) places this size between the needed suffix and the ceiling. Taking minima gives exact occupancy. If a growth event is required, the old history length equals the current capacity and is strictly below the ceiling. Thus the [direct widening](ReservationWiden.md) prerequisite is automatic.

[NWMemoryStudy](../Experiments/NWMemoryStudy.lean) compares equal operand semantics with different amounts of spare space in [NWMemory](Data/NWMemory.csv). Unit increments use no spare slots but can require quadratic total replacement work. Treating every allocated position as a valid distance would change accepted streams. Reproduce with `lake exe ReservedRingStudy NWMemory | cmp - Research/Data/NWMemory.csv`.

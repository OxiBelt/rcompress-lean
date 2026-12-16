# Leave stale entries behind inactive bits

At time t exactly t rows have been inserted. With w positive slots,
an age d uses physical index (t−d) modulo w. Before reading the
array, require a set bit at d−1. On a nonempty insertion write
index t modulo w and shift in a one. On an empty insertion shift
in a zero and leave the physical array unchanged.

[StampedRows](../RCompress/Algorithms/Waves/StampedRows.lean) proves the modular-index inequality needed to keep each older
live value separate from the new write. It requires 0 < d < w and
d ≤ t. At capacity zero there is no valid age. The Lean model uses
a bounds-aware update. A native implementation must guard zero
capacity before evaluating any remainder.

[JClockStudy](../JClockStudy.lean) compares the guarded reader, raw slots and a materialized
reference through 1,033 insertions per capacity. At width 258,
56,729 raw queries see a stale value. Reproduce [JClock](Data/JClock.csv) with `lake exe JClockStudy | cmp - Research/Data/JClock.csv`.
A stale object can keep referenced storage alive. The slot bound
alone gives no bound on retained variable-size object graphs. A port
should manage the lifetime of witness storage independently of
logical visibility.

# Logarithmic event bound with explicit coefficients

[ResizeLimit](../RCompress/Algorithms/Reservation/ResizeLimit.lean) first bounds the number of emitted entries by any number of untruncated steps that would reach the ceiling. The first positive allocation gives at least one slot. Subsequent groups of B steps double the capacity, yielding the logarithmic bound for any fixed multiplier above one. An arbitrary-precision multiplication or division is not a unit-time machine instruction.

[NMEventsStudy](../Experiments/NMEventsStudy.lean) exercises ratios down to 65/64 and mathematical horizons through 2^62−16 in [NMEvents](Data/NMEvents.csv). A small numerator gap can still yield large constants. The linear fallback bound matters for tiny windows. Reproduce with `lake exe ReservationJointStudy NMEvents | cmp - Research/Data/NMEvents.csv`.

# Index a policy without walking the chain

[ShiftedPivot](../RCompress/Algorithms/Reservation/ShiftedPivot.lean) combines the [two shift identities](ReservationShift.md) in the order dictated by the [least qualifying parent](ReservationPivot.md). Set n = v+1. For k below L = floor(log₂ n), the requested parent is

    J(v,k) = ((floor(n/2^(k+1)) + 1) · 2^k) − 2.

The quantity before subtraction is at least two, so the result does not depend on silent saturation. At zero no positive event is needed. A request outside this domain must pass the feasibility check before any shift.

[NVPivotStudy](../Experiments/NVPivotStudy.lean) compares with iterating the two growth maps over 4,550 ceilings in [NVPivot](Data/NVPivot.csv). Savings here count arithmetic steps in a word model. There are no native instruction measurements. Reproduce with `lake exe GrowthShiftStudy NVPivot | cmp - Research/Data/NVPivot.csv`.

# Full minimax oracle equality

[MinimaxAgreement](../RCompress/Algorithms/Reservation/MinimaxAgreement.lean) proves an impossible original ceiling must fail during the first pass. For a feasible ceiling, both [the optimized solver](ReservationPolicy.md) and [exhaustive selection](ReservationExhaustive.md) return winners. Uniqueness gives identical schedules independent of generation order. An empty schedule at zero remains a positive answer.

[NSStrongStudy](../Experiments/NSStrongStudy.lean) visits 400 rational parameter settings and all horizons through seven in [NSStrong](Data/NSStrong.csv). Each positive list is independently checked for its endpoint and step feasibility. The exhaustive branch is an oracle for bounded validation and is absent from the executable fast solver. Reproduce with `lake exe GrowthMinimaxStudy NSStrong | cmp - Research/Data/NSStrong.csv`.

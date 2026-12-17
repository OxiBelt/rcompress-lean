# Random access to each optimal growth event

[PowerSchedule](../RCompress/Algorithms/Reservation/PowerSchedule.lean) sets k = floor(log₂(v+1)). For chronological index i starting at zero, reject i ≥ k. Otherwise the next capacity is

    ((v+1) >> (k−1−i)) − 1.

The [halving identity](ReservationBinary.md) proves the complete reversed list formula. Reversing the index gives the checked lookup. A future decoder can store v and a countdown, with k computed once. This removes table allocation and the event list when this policy applies. Each request uses one shift after the range test, under a word-operation model with adequate capacity width.

[NOClosedStudy](../Experiments/NOClosedStudy.lean) compares all chronological entries of 85 schedules with the independent walk in [NOClosed](Data/NOClosed.csv). Operand widths are unbounded in Lean. Narrowing the model needs checked shifts and additions. The formula applies only to the stated budgets or a separately proved equivalent memory and cost regime. Reproduce with `lake exe GrowthBinaryStudy NOClosed | cmp - Research/Data/NOClosed.csv`.

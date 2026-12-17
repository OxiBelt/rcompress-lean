# A three-way interface for bounded planning

[MarkDecision](../RCompress/Algorithms/Reservation/MarkDecision.lean) returns an exception or a checked optional schedule. A present list, including an empty one, means that an optimum was found. A completed absent list means no schedule meets the constraints. A resource exception means this computation could not finish with the supplied caps. The [exact admission theorem](ReservationExactAdmission.md) and [global solver theorem](ReservationPackedOracle.md) give the complete semantics.

[NQViewStudy](../Experiments/NQViewStudy.lean) compares with enumeration through ceiling twelve in [NQView](Data/NQView.csv). It found 769 schedules, including 147 empty ones, and 315 proved negative answers. One must preserve all three cases when deciding whether to try a different planning algorithm. Reproduce with `lake exe GrowthAdmissionStudy NQView | cmp - Research/Data/NQView.csv`.

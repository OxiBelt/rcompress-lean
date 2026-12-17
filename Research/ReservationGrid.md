# Minimum cumulative budget on an integer grid

[TrafficThreshold](../RCompress/Algorithms/Reservation/TrafficThreshold.lean) evaluates a = min(2d, h, p−d). When a > d, return ceil(a²/(a−d)). The equivalence with the [joint test](ReservationExactCurve.md) justifies both the answer and rejection. It uses a constant number of integer operations. Their bit cost depends on operand widths. Reject d = 0 at the API boundary and check multiplication and addition before narrowing into any fixed-size type.

[NMWinnerStudy](../Experiments/NMWinnerStudy.lean) tabulates minimum and maximum returned numerators by denominator in [NMWinner](Data/NMWinner.csv). A failed uniform query leaves a fixed finite planning problem open. Reproduce with `lake exe ReservationCurveStudy NMWinner | cmp - Research/Data/NMWinner.csv`.

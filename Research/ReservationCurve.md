# The entire rational Pareto frontier for replacement arrays

[JointEnvelope](../RCompress/Algorithms/Reservation/JointEnvelope.lean) defines rational efficiency by quantifying over every positive multiple of a common denominator. Any rational competitor can be put on such a grid. The [fixed-grid proof](ReservationEfficient.md) applies at every refinement of an exact point. Conversely a feasible triple projects to a = min(2d, h, p−d), then to the exact triple at multiplier a−d. If no coordinate can improve, the input already satisfies d < h ≤ 2d, p = h+d and h² = r(h−d).

In ratio coordinates this is precisely (A, A+1, A²/(A−1)) for 1 < A ≤ 2. The result measures fully materialized replacements under simultaneous constraints at every positive stopping length, uniformly over ceilings. In-place growth, segmented storage, bytes other than ring slots and latency of an individual allocation require their own objectives.

[NMSharpStudy](../Experiments/NMSharpStudy.lean) classifies the sample in [NMSharp](Data/NMSharp.csv). A further 2,494 settings were dominated already on their original grid. Picking one global winner from the efficient curve would discard meaningful workload choices. Reproduce with `lake exe ReservationCurveStudy NMSharp | cmp - Research/Data/NMSharp.csv`.

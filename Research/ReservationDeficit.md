# A quadratic deficit remains after integer slack

[ScaledGap](../RCompress/Algorithms/Reservation/ScaledGap.lean) uses 2axt ≤ (ax)²+t² and multiplies the strict integer deficit by x². The remaining term has nonnegative coefficient r−2a and is bounded using t ≤ ax+3d. This leaves a quadratic x² term after paying linear slack. The factor-three destination bound follows at large enough capacities.

[NMGapStudy](../Experiments/NMGapStudy.lean) checks boundary products at and above the anchor in [NMGap](Data/NMGap.csv). It includes a rounded endpoint even if a particular previous work level would refuse that destination. The proof makes only the stated algebraic assumptions. Reproduce with `lake exe ReservationJointStudy NMGap | cmp - Research/Data/NMGap.csv`.

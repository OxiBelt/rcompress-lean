# Generalize doubling to any integer factor

[FactorProof](../RCompress/Algorithms/Reservation/FactorProof.lean) uses t = a−1 to avoid a zero denominator. The geometric sum times t plus one equals a to the number of terms. Substitution at the first request after each capacity gives the rational budget inequalities. Subtracting the four-times threshold from the numerator leaves (a−2)². This proves optimality within the integer geometric certificates only.

[NLFactorStudy](../Experiments/NLFactorStudy.lean) evaluates the exact sums and the local budget conditions in [NLFactor](Data/NLFactor.csv). These are theoretical integer counts. A capacity cap between one and two needs a different schedule and is considered separately. Reproduce with `lake exe ReservationGrowthStudy NLFactor | cmp - Research/Data/NLFactor.csv`.

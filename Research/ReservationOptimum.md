# The full optimal history under strict reach

[ExactMaximum](../RCompress/Algorithms/Reservation/ExactMaximum.lean) uses [the optimum predecessor](ReservationCheapest.md) at each positive level. The result is the target followed by the chain of E(L(v)−1) down to the first positive endpoint. This costs L(v) allocations. At zero the policy returns the empty list, with no loss. The certificate quantifies over every admitted alternative and every declared allowance, hence the [general solver](ReservationCertificate.md) agrees exactly.

[NTEqStudy](../Experiments/NTEqStudy.lean) checks this result for six different constant steps in [NTEq](Data/NTEq.csv). A constant increment can force many more events than a logarithmic growth rule. The proof depends on the local reach criterion and does not require a specific complexity class for L(v). Reproduce with `lake exe GrowthDirectStudy NTEq | cmp - Research/Data/NTEq.csv`.

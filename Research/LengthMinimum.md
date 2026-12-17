# Exact capacity of the entire stream response

[ExactCapacity](../RCompress/Algorithms/Checkpoint/Variable/ExactCapacity.lean) composes the rank, a realizing source and the original independent feed to witness the upper bound. For necessity, equal saved states force a single restored result. Equality of that result forces equality of the dense ranks. Every integer has a representative, so the smaller state set cannot accommodate them all.

[NGMinimumStudy](../Experiments/NGMinimumStudy.lean) checks the round trip and a concrete reduced-capacity counterexample in [NGMinimum](Data/NGMinimum.csv). The representation model gives the policy, trace, reach and grant as shared information. Neither old length nor old values may arrive by another channel. The theorem concerns the exact finite state count, without assuming these functions run at any particular speed. Reproduce with `lake exe VariableFaultStudy NGMinimum | cmp - Research/Data/NGMinimum.csv`.

# A finite certificate for arbitrary rational weights

[SupportWitness](../RCompress/Algorithms/Reservation/SupportWitness.lean) starts with (1,0). Each cheaper choice contributes the [cross-product threshold](ReservationWeightOrder.md) at which the proposed choice first ties it. A nonzero original supporting weight rules out a competitor strictly better on both axes. Induct over the finite list of competitors, retaining the larger of the current required ratio and the new lower endpoint. This yields a witness from a list of at most one more entry than the number of cheaper choices.

[NVWitnessStudy](../Experiments/NVWitnessStudy.lean) constructs a supporting endpoint for every observed minimizer in [NVWitness](Data/NVWitness.csv) and rechecks its score on all stored choices. Counts include repeated winners for different weights and all tied winners. Reproduce with `lake exe GrowthWeightsStudy NVWitness | cmp - Research/Data/NVWitness.csv`.

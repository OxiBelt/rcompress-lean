# The uniform factor four is exact

[UniformThreshold](../RCompress/Algorithms/Reservation/UniformThreshold.lean) specializes rational comparison and the finite obstruction. For sufficiency scale the componentwise doubling proof to the requested denominator. For necessity the impossibility theorem removes all dependence on a particular algorithm. The conclusion concerns deterministic online consumption with each horizon admissible. It does not constrain randomized schedules or sparse and lazily initialized storage.

[NLTightStudy](../Experiments/NLTightStudy.lean) examines the doubling path at demands 2^i+1 where the cumulative charge is 4·2^i−1. At denominator d, this plan still fits one grid step below four exactly when that demand does not exceed 5d on the tested powers. [NLTight](Data/NLTight.csv) includes capacities through 2^62 using integer arithmetic alone. Reproduce with `lake exe ReservationGrowthStudy NLTight | cmp - Research/Data/NLTight.csv`.

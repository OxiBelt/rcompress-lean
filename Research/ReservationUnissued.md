# Future reservations cannot affect earlier charges

[GrowthCheckpoint](../RCompress/Algorithms/Reservation/GrowthCheckpoint.lean) inducts over the newest-first future list. Each future capacity strictly exceeds the last past capacity. At a covered earlier demand the direct price evaluator skips all of them. This proves the [active interval](ReservationIssued.md) can be evaluated entirely from past state. It also identifies the next strict capacity increase.

[NWBillStudy](../Experiments/NWBillStudy.lean) checks 28,672 prefix splits of 4,096 plans through twelve in [NWBill](Data/NWBill.csv). The transition checks charge the new event exactly at one more than the previous capacity. A check based on reaching the old capacity would allocate one byte too soon. Reproduce with `lake exe ReservedRingStudy NWBill | cmp - Research/Data/NWBill.csv`.

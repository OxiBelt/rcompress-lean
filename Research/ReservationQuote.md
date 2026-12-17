# Streaming efficient choices

[PriceIndex](../RCompress/Algorithms/Reservation/PriceIndex.lean) checks k < L before evaluating the mask and price. It returns an absent option for duplicate representations and out-of-range positions. The [descriptor formula](ReservationFields.md) is exact only for the retained position. The order proof applies to a sequential scan from zero to L−1 and gives the same list as the original construction.

[NVTariffStudy](../Experiments/NVTariffStudy.lean) checks all retained records and five out-of-range positions per case in [NVTariff](Data/NVTariff.csv). At v = 0 the call returns no indexed event and the complete frontier still has the special empty history. Reproduce with `lake exe GrowthWeightsStudy NVTariff | cmp - Research/Data/NVTariff.csv`.

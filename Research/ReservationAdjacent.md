# Exact exchange rates between efficient choices

[PriceCrossover](../RCompress/Algorithms/Reservation/PriceCrossover.lean) locates the next retained index after i. The parent at i+1 remains unchanged through that retained index j. Accordingly the [marginal price](ReservationMarginalPrice.md) applies once. The gain in worst excess follows from the [descriptor formula](ReservationFields.md). The ratio between these differences is exact, with no rounding to a code tier.

[NVPairStudy](../Experiments/NVPairStudy.lean) reports the changes and reduced integer ratios in [NVPair](Data/NVPair.csv). At 32,768 successive increases range from one to 16,383 for one unit of benefit each. At 2^24−16 the final step reduces excess by twenty at a write cost of seven. The marginal prices need not increase per unit of benefit. Reproduce with `lake exe GrowthWeightsStudy NVPair | cmp - Research/Data/NVPair.csv`.

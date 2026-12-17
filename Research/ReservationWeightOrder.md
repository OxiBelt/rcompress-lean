# Exact ordering of weight ratios

[SupportingWeights](../RCompress/Algorithms/Reservation/SupportingWeights.lean) orders weight pairs (a,b) by the ratio b/a using nonnegative cross products. Positive b with a zero denotes the vertical endpoint. To prefer a higher-write choice with lower excess, the required ratio is at least the extra writes divided by the saved excess. For a dearer competitor the comparison reverses. The derivation covers equality on either axis without division.

[NVSlopeStudy](../Experiments/NVSlopeStudy.lean) verifies the orientation against the actual weighted price in [NVSlope](Data/NVSlope.csv). The all-zero control is included to exercise arithmetic but is not admissible evidence of support. Cross products may require a wider type than the coordinates themselves. Reproduce with `lake exe GrowthWeightsStudy NVSlope | cmp - Research/Data/NVSlope.csv`.

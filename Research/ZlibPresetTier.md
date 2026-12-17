# Ten visible-history thresholds

[VisibleThreshold](../RCompress/Formats/Zlib/Preset/VisibleThreshold.lean) ranks a length by counting the thresholds it meets. The list consists of zero, sixteen and the eight advertised zlib windows from 256 through 32,768. The threshold 4,096 coming from a four-byte raw allowance is already an advertised window. The full probe family introduces no other cutoffs.

Monotonicity of the rank alone would permit distinct thresholds to collapse. The proof also establishes a strict increase when crossing a listed boundary, so rank comparisons at those values reflect the original inequalities.

[NBRankStudy](../Experiments/NBRankStudy.lean) checks every length in the closed range, including exact endpoints. [NBRank](Data/NBRank.csv) records the size and bounds of each rank interval. Reproduce with `lake exe PresetTierStudy NBRank | cmp - Research/Data/NBRank.csv`.

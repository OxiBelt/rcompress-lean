# A real optimum unreachable by every nonzero linear weighting

[MixedPriceOracle](../RCompress/Formats/Shared/Search/Trade/MixedPriceOracle.lean) uses a length-four population, three ShiftAll fields and one target. Two separate source addresses give that target. The three prices are as follows.

| Choice | Setup | Query | Reserved bits |
|---|---:|---:|---:|
| Scan | 0 | 12 | 0 |
| Post | 12 | 4 | 250 |
| Project | 4 | 3 | 272 |

One tenth of the first point plus nine tenths of the last has coordinates (3.6, 3.9, 244.8), strictly smaller than posting on every axis. That combination explains the scalar obstruction. It is not itself an admissible assignment. The executable cap instead selects posting at 250 through 271 bits, then projection at 272. [MASmallStudy](../Experiments/MASmallStudy.lean) verifies those transitions in [MASmall](Data/MASmall.csv). Reproduce with `lake exe BrotliLimitsStudy MASmall | cmp - Research/Data/MASmall.csv`.

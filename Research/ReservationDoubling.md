# A uniform two, three, four guarantee

[Twice](../RCompress/Algorithms/Reservation/Twice.lean) constructs powers through the first sufficient bound and clips to the requested ceiling. For a doubling from x to 2x, the first new demand is x+1. The old and new arrays coexist at 3x, and the cumulative charge through 2x is 4x−1. Other demands in the interval are easier. Clipping preserves all three bounds.

[NLDoubleStudy](../Experiments/NLDoubleStudy.lean) checks every demand through 32,768, then probes the interval boundaries at larger ceilings up to 2^62−16. [NLDouble](Data/NLDouble.csv) includes the number of probes and a numerator and denominator for the largest observed traffic ratio per row. The huge ceilings use integer prices only. No arrays of those lengths are allocated. Reproduce with `lake exe ReservationGrowthStudy NLDouble | cmp - Research/Data/NLDouble.csv`.

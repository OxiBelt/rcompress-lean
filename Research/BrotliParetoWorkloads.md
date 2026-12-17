# Built-in frontiers across five separate request distributions

[StandardCharges](../RCompress/Formats/Shared/Search/Trade/StandardCharges.lean) preserves separate frontiers for each base length and workload. [MARealStudy](../Experiments/MARealStudy.lean) reports the charge of every selected witness in [MAReal](Data/MAReal.csv). The projectedFamilies column uses zero-based positions in the family list returned for the standard transform array. A dash indicates no live projection.

| Target selection per length | Efficient rows over 21 lengths | Largest frontier |
|---|---:|---:|
| First source ID once | 84 | 4 |
| Last ID sixteen times | 84 | 4 |
| First word under every transform, omitting empty results | 856 | 51 |
| Equal-length run of byte 255 | 84 | 4 |
| 542-byte target | 21 | 1 |

The equal-length run is checked as a miss by the final writer study. The cost model counts all pairs in a direct class scan even for a first-ID hit. The ascending original-ID oracle can stop earlier and has a different work model. The reported frontiers are for the stated three paths only. Reproduce with `lake exe BrotliLimitsStudy MAReal | cmp - Research/Data/MAReal.csv`.

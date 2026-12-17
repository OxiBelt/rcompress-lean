# The exact message width at every fixed chunk length

[ExactGranularity](../RCompress/Formats/Brotli/Segmentation/ExactGranularity.lean) proves the following complete table when the receiver knows the chunk length.

| Length | Required bits |
|---|---:|
| 0 | 0 |
| 1 | 3 |
| 2 | 5 |
| 3 | 7 |
| 4 | 8 |
| 5 | 9 |
| 6 | 10 |
| 7 to 8 | 11 |
| 9 to 15 | 12 |
| 16 and above | 13 |

The reference encoder searches the sorted set for an ordinal and the decoder indexes the same set. These operations witness feasibility. A practical four-byte lookup merits separate synthesis so the rank search need not run on every query. [MCLimitsStudy](../Experiments/MCLimitsStudy.lean) checks rank reconstruction in [MCLimits](Data/MCLimits.csv). Reproduce with `lake exe BrotliPhasesStudy MCLimits | cmp - Research/Data/MCLimits.csv`.

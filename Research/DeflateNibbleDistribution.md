# Classify under different workload distributions

[NibbleDistribution](../RCompress/Formats/Deflate/Coupled/NibbleDistribution.lean) adds a classifier starting at offset seven. On a unique
value return immediately. On a miss read eight and nine
together, reusing the first byte. The proof retains the full
three-read result and demonstrates opposite outcomes on
origins 103 and 139.

[KNPriceStudy](../KNPriceStudy.lean) counts observations and dependent rounds before exact
header validation. A fixed triple uses three observations in
one round. The adaptive pair uses one or two sequential rounds.
The shortcut uses one or three observations in one or two
rounds. The model assumes all independent probes can proceed
together. It ignores arithmetic and cache-line costs.

| Workload | Fixed | Adaptive | Shortcut |
|---|---:|---:|---:|
| One of each | 726 / 242 | 463 / 463 | 616 / 429 |
| Six selected origins | 18 / 6 | 11 / 11 | 8 / 7 |
| 300 extra at 103 | 1,626 / 542 | 1,063 / 1,063 | 916 / 729 |
| 300 extra at 139 | 1,626 / 542 | 763 / 763 | 1,516 / 1,029 |

Entries give reads / rounds. [KNPrice](Data/KNPrice.csv) computes separate
frontiers per trace. The two-read optimality theorem imposes
no ranking on unrestricted plans. Reproduce with `lake exe KNPriceStudy | cmp - Research/Data/KNPrice.csv`.

# Six workload frontiers for frame bytes, input retention and slot writes

[HorizonFrontier](../RCompress/Formats/Zstd/Templates/Schedule/HorizonFrontier.lean) charges one logical store per active edit plus 241 per fresh batch ledger. The input coordinate is the largest sum of source byte lengths in any batch, assuming earlier batches can be released. It also approximates a buffering delay at constant input rate, with the final indicator available. No CPU cost or wall-clock latency is inferred.

| Workload of 912 bytes | Frontier settings | Distinct triples | Minimum wire bytes |
|---|---:|---:|---:|
| Repeated ties | 26 | 20 | 484 |
| Spaced ties | 34 | 28 | 594 |
| Constant run | 26 | 20 | 10 |
| Narrow range | 24 | 18 | 482 |
| Wide sequence | 26 | 20 | 921 |
| Shifting ranges | 37 | 30 | 603 |

The grid spans twelve block widths and seven horizons. Identical prices at different parameters remain visible. On shifting ranges at width 19, increasing the horizon from three to four raises the wire size from 899 to 929 bytes. The change moves the cuts. A monotone search over horizon would need another argument.

[KQFrontierStudy](../KQFrontierStudy.lean) checks that every discarded row is dominated by a retained row and exports all of them in [KQFrontier](Data/KQFrontier.csv). Reproduce with `lake exe KQFrontierStudy | cmp - Research/Data/KQFrontier.csv`.

# Minimax and ordinary policies on six independent workloads

[HorizonCurves](../RCompress/Formats/Zstd/Templates/Schedule/Robust/HorizonCurves.lean) keeps the [same source and extent grid](ZstdScheduleFrontier.md) and adds minimax caps of zero, three and six. All rows are available for alternative hardware models. The table counts the actual nondominated rows and distinct cost tuples. Eligibility for the last column requires a positive exit-visit count.

| Workload | Frontier rows | Distinct tuples | Improved wires across grid | Frontier rows using extra probes |
|---|---:|---:|---:|---:|
| Repeated ties | 56 | 25 | 12 | 9 |
| Spaced ties | 66 | 32 | 14 | 8 |
| Constant runs | 47 | 20 | 0 | 0 |
| Narrow range | 45 | 18 | 0 | 0 |
| Wide sequence | 47 | 20 | 0 | 0 |
| Shifting ranges | 69 | 32 | 5 | 5 |

One final batch makes no exit probes, so several policies can tie. No minimax setting on this grid produced a larger wire than its ordinary comparator. The [separate expansion family](ZstdExactStorage.md) is a reason to retain a hard cap when size is critical. A zero result on this grid is no general safety guarantee.

[KRCurveStudy](../KRCurveStudy.lean) checks that every removed row is dominated by an actual survivor and includes a signed size difference in [KRCurve](Data/KRCurve.csv). Reproduce with `lake exe KRCurveStudy | cmp - Research/Data/KRCurve.csv`.

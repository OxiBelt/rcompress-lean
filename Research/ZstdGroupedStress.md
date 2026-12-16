# Measure sparse comparisons across the complete search

## Whole-search certificate

Sum the [row ledgers](ZstdGroupedStudy.md) before
applying the strict integer threshold. [GroupedStress](../RCompress/Formats/Zstd/Reverse/GroupedStress.lean) proves
this is sufficient for lower modeled cost over the
entire set of rows with a common overhead tariff.
Each row is generated with the grouped recurrence.
Its proposals match the [reference recurrence](WaveGroupedStep.md).

[HStressStudy](../HStressStudy.lean) reuses the [two stress sources](WaveFrontierOutputCost.md)
at width eight, history sixteen and depth three. The
first eight fields through length 24 matched the
ungrouped extended run exactly. Reproduce [HStress](Data/HStress.csv)
with `lake exe HStressStudy | cmp - Research/Data/HStress.csv`. Extend to 28 bytes with
`lake exe HStressStudy --extended`.

| Source | n | List floor | Grouped tests | Ordinal budget | Exclusive overhead limit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Period four | 24 | 110,301,388 | 77,641 | 123,688 | 1,418 |
| Binary | 24 | 772,137,040 | 137,169 | 234,539 | 5,139 |
| Period four | 28 | 739,343,944 | 351,377 | 522,924 | 2,457 |
| Binary | 28 | 8,273,695,342 | 655,281 | 1,035,416 | 13,115 |

The full and ordinal weights are both one. The
per-proposal overhead is a variable, covering key
computation, mapping, storage and other work. Compare
each workload separately. Lower bounds at 26 and
28 bytes come from the proved relation to the retained
row sizes. They are not empirical instrumentation of
billions of calls.

## Remaining pressure

The binary 28-byte case still retains 308,982 labels
summed over its rows, with 34,592 at the root.
Grouped selection preserves those exact lists and
requires occurrence tracking and a map. It offers no
reduction in stored-label count and no measured CPU
throughput result. The arithmetic of the list floor
also exceeds 32 bits here. Use sufficiently wide
counters for later comparisons.

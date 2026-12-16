# Four independent prices for each workload

[CappedMetrics](../RCompress/Formats/Zstd/Templates/Schedule/Robust/CappedMetrics.lean) represents the ordinary scheduler by an absent budget and the minimax policy by a present budget, including zero. The distinction matters because the two can make different equal-price choices. Both charge initialization and ordinary active edits. Only the minimax branch adds seed entries and exit scans.

Retained input counts bytes in the largest batch. It excludes the ledger and emitted output. All four price axes are minimized. A longer horizon can improve wire size or reduce resets while increasing retention. A single aggregate score would erase this information.

[KRMetricsStudy](../KRMetricsStudy.lean) exports the four coordinates for every tested setting in [KRMetrics](Data/KRMetrics.csv). Reproduce with `lake exe KRMetricsStudy | cmp - Research/Data/KRMetrics.csv`.

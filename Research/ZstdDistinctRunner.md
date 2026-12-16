# A one-pass top two over repeated keys

[DistinctMaximum](../RCompress/Formats/Zstd/Templates/Schedule/Robust/DistinctMaximum.lean) starts with the absent key. Ignore a repeated current leader. A strictly higher incoming value promotes its key, demoting the old height to the rival maximum. Otherwise raise the rival maximum from the new distinct key. These operations require constant retained state besides the immutable score array.

A repeated occurrence of a leading key carries no new risk. A different key with equal height does. A naive second order statistic confuses these two cases and may suppress a profitable commitment. The adversarial test includes artificial score functions to exercise ordering independently of a particular compression job.

[KRTopStudy](../KRTopStudy.lean) records equal heights and incorrect results of the occurrence-based method in [KRTop](Data/KRTop.csv). Reproduce with `lake exe KRTopStudy | cmp - Research/Data/KRTop.csv`.

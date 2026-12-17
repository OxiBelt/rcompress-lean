# An exact recurrence for paired-mask counts

[PairCount](../RCompress/Formats/Brotli/Snapshots/PairCount.lean) defines mass as the length of the proved duplicate-free language. For a word of positive length, sum the preceding masses at precisely the reachable clipped states. A mass is always positive since even an all-zero byte string has a valid trace. For monotonicity, append arbitrary bytes and recover the shorter pair by truncation.

Two shortcuts fail. Distinct tags can induce the same counter pair when a channel is inactive. Even distinct raw counter pairs can emit identical tails when the remaining length is too short. At length one and fresh counters, every byte induces the same pair of marked heads. Counting raw tags would give five.

[MICountStudy](../Experiments/MICountStudy.lean) records both incorrect recurrences and the exact value in [MICount](Data/MICount.csv). The aggregate excess through length ten is 86,667 and 29 respectively. These failures motivate the remaining-length argument in the dynamic program. Reproduce with `lake exe MaskLanguageStudy MICount | cmp - Research/Data/MICount.csv`.

# The conventions have disjoint accepted languages

[OneConvention](../RCompress/Formats/Container/Profiles/OneConvention.lean) first reconciles the deterministic syntax results. Compact closure permits only data and padding. Such a list has no footer witness. Extended closure requires exactly one footer. These facts exclude the apparent loophole where separate interpretations might parse the same bytes into different valid structures.

[NKExclusiveStudy](../Experiments/NKExclusiveStudy.lean) checks all flags and eight arrangements, accepting a convention if either placement policy passes. [NKExclusive](Data/NKExclusive.csv) includes missing and duplicate footers, metadata-free files with several resources and a trailing padding case. This classifies structural interpretations before decoding payloads. Reproduce with `lake exe ProfileConversionStudy NKExclusive | cmp - Research/Data/NKExclusive.csv`.

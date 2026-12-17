# Reuse a successful DEFLATE parse across the entire settings grid

[TokenReport](../RCompress/Algorithms/Reservation/TokenReport.lean) assumes the ordinary full 32 KiB DEFLATE horizon and no preset. A single accepted expansion supplies its scalar semantics. Grouping and history strategy are independent of that semantics, so the alternate log can be obtained by regrouping tokens and adding sizes.

This does not justify transferring a log across changes of parse, tree interpretation or dictionary. It does not remove the cost of reading the original tokens. [ODSourceStudy](../Experiments/ODSourceStudy.lean) tests six delivery widths and three schedules on each externally generated control in [ODSource](Data/ODSource.csv), including a separate projected and independently decoded answer. Reproduce with `lake exe CompactSurveyStudy ODSource | cmp - Research/Data/ODSource.csv`.

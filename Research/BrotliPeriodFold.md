# One incumbent across arbitrary period sequences

[RollingMinimum](../RCompress/Formats/Brotli/Snapshots/Order/RollingMinimum.lean) carries a proposal and a fixed list of counters. Each event updates the best row and its meter together. Coverage of an earlier candidate is preserved by nonincreasing prices. Duplicate periods and empty lists require no special assumptions. A later equal offer cannot dislodge an earlier optimum.

The implementation still receives a list of periods. It does not retain a list of emitted candidates. The between-iteration state comprises the current proposal, totals and the input needed for new assessments. The search and the filter require temporary space. In particular, a full walk of all labels for every filter invocation may dominate a small optimizer.

[MQFoldStudy](../Experiments/MQFoldStudy.lean) tests empty menus, increasing, decreasing and duplicated sequences. In [MQFold](Data/MQFold.csv), 1,170 visits split into 70 outside cases, 1,036 lower-bound rejections and 64 paid offers. Reproduce with `lake exe ScreenOffersStudy MQFold | cmp - Research/Data/MQFold.csv`.

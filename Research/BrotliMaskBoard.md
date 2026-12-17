# One reusable row per suffix length

[WeightTable](../RCompress/Formats/Brotli/Snapshots/WeightTable.lean) pushes constant rows for lengths zero through three, then computes each new row from the last completed one. A ranker for n bytes first needs counts at length n−1. A board of n rows therefore suffices without an extra complete row for length n.

The logical board holds twelve natural numbers per row. Extending beyond the dictionary domain can require large integers. The construction uses an ordered fold and a range list. A port can generate the same row indices with a counter and keep only the completed board and one update register set during setup.

[MJPlanStudy](../Experiments/MJPlanStudy.lean) covers empty, singleton, boundary and long synthetic words. Matrix cells and direct source round trips are tested separately in [MJPlan](Data/MJPlan.csv), including nonzero incoming states. Reproduce with `lake exe MaskRankStudy MJPlan | cmp - Research/Data/MJPlan.csv`.

# At most one missing Pareto point

[InteriorPoint](../RCompress/Formats/Brotli/Snapshots/Order/InteriorPoint.lean) uses only two strict integral inequalities. If the left optimum fails to dominate x, then its total is strictly smaller and its prior is strictly larger. Equality in the primary coordinate is excluded by the secondary objective. Subtracting gives a gap of at least two between their final widths. The same argument from x to the right optimum needs another two units.

A total width range of four leaves no slack. Both gaps must be exactly two, and each step changes both integer coordinates by exactly one. Thus no other shape of hidden point is possible. The argument bounds distinct cost coordinates, not the number of label permutations achieving a point.

[MPGapStudy](../Experiments/MPGapStudy.lean) enumerates extreme pairs and compatible third points for five width limits and five prior ranges. [MPGap](Data/MPGap.csv) includes a physical-price test on these abstract points. Existence of an interior coordinate in the interval alone does not establish an attainable order. Reproduce with `lake exe TailGeometryStudy MPGap | cmp - Research/Data/MPGap.csv`.

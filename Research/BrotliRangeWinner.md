# An exact complete scan with one rolling mask array

[RollingScreen](../RCompress/Formats/Brotli/Snapshots/Order/RollingScreen.lean) runs the prefix fold through M = floor((L−1)/8), with truncated subtraction. All positive units smaller than one full-row span are now covered. The explicit scan and range fold use the same period order, so they agree even when different periods tie.

The result record contains the final mask level for inspection. The output path can release that array after reading the winning proposal. During the search it remains live alongside the candidate's optimization table. The 8 KiB support bound cannot be substituted for the peak of all live objects.

[MRFoldStudy](../Experiments/MRFoldStudy.lean) verifies the complete state, actual emitted row, all successful reads and the first failure for each workload. See [MRFold](Data/MRFold.csv). Reproduce with `lake exe RangeRowsStudy MRFold | cmp - Research/Data/MRFold.csv`.

# Count work once per class across lengths

[ProbeTranspose](../RCompress/Formats/Shared/Search/ProbeTranspose.lean) views the measured costs as a finite matrix. Rows range over base lengths. Columns range over the original class partition of the transform array. A missing population zeros an entire row. An excluded core or incompatible affix zeros an entry.

The order of summation is used in the proof. A deployed query need not materialize a matrix. It can route a positive core directly to its unique length and handle the fixed empty-core pages separately.

[LXCountStudy](../Experiments/LXCountStudy.lean) records the checks in [LXCount](Data/LXCount.csv). Reproduce with `lake exe BrotliLengthsStudy LXCount | cmp - Research/Data/LXCount.csv`.

# A fixed linear update with sixteen additions

[LinearColumns](../RCompress/Formats/Brotli/Snapshots/LinearColumns.lean) stores the twelve counts in increasing state address order. The first four rows for lengths zero through three are checked against the general recurrence. Every subsequent update takes the same linear map. Six outputs are copies. The other six sum groups of 5, 4, 4, 3, 3 and 3 old cells, requiring sixteen binary additions in this schedule.

Compute all right-hand sides from the old row before overwriting any live value. The theorem proves equivalence to the twelve-state grid. It makes no lower-bound claim for the number of additions. Common subexpressions or a different recurrence might reduce it further.

[MILinearStudy](../Experiments/MILinearStudy.lean) records the implied operation count and the distinct fresh and worst-arrival widths in [MILinear](Data/MILinear.csv). The count multiplies sixteen by the number of steady updates. Integer cost and storage width are excluded from that multiplication. Reproduce with `lake exe MaskLanguageStudy MILinear | cmp - Research/Data/MILinear.csv`.

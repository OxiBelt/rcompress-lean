# A reversal identity for every legal route

[DualPath](../RCompress/Formats/Zstd/Templates/Schedule/Robust/DualPath.lean) reverses an arbitrary legal mark sequence. A plain step appends its same price without changing the table. A coded step becomes the final coded choice in the reverse path. Its edge and the incoming-credit correction cancel by [the directed identity](ZstdExitToll.md).

The equality is between optimization problems, independent of terminal tie order. Reversing compressed bytes would not implement this transformation. Reverse the jobs and marks, then render the actual input chunks in their required order.

[KRDualStudy](../KRDualStudy.lean) preserves the failure count for the uncorrected rule in [KRDual](Data/KRDual.csv). Reproduce with `lake exe KRDualStudy | cmp - Research/Data/KRDual.csv`.

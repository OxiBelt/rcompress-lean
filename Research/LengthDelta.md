# Compare known and unknown lengths directly

[WidthSurcharge](../RCompress/Algorithms/Checkpoint/Variable/WidthSurcharge.lean) uses address-list equality in the sparse regime. In the dense regime every surviving old position is visible, so the known-base key is precisely the c-byte suffix. All shorter admitted lengths fit after one extra bit. In contrast, a fixed sparse key fills every possible bit pattern of its minimum width.

[NGDeltaStudy](../Experiments/NGDeltaStudy.lean) exercises literal runs, near and far copies, mixed distances and references following a literal lead at every reach through five windows in [NGDelta](Data/NGDelta.csv). The surcharge comparison needs the stated sufficiently long base. Supplying a specific short length can remove more uncertainty. Reproduce with `lake exe VariableSuccessStudy NGDelta | cmp - Research/Data/NGDelta.csv`.

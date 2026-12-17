# Find the nearest leader with three flag tests

[LastLeader](../RCompress/Formats/Brotli/Segmentation/LastLeader.lean) tests positions i, i−1 and i−2 with saturating subtraction. If none is a leader, the only remaining possibility under the ownership invariant is i−3. The owner is a relative index into the whole word and may be in an earlier packet or tile.

The proof uses a correct boundary mask. For an arbitrary supplied bit pattern the fallback may not identify a real owner. The complete decoder must either construct or verify the mask.

[MDOwnerStudy](../Experiments/MDOwnerStudy.lean) records the checks in [MDOwner](Data/MDOwner.csv). Reproduce with `lake exe BrotliLanesStudy MDOwner | cmp - Research/Data/MDOwner.csv`.

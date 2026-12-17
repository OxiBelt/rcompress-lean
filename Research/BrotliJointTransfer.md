# Move a complete bitset by one counter digit

[OneDigitTransfer](../RCompress/Formats/Brotli/Segmentation/OneDigitTransfer.lean) extracts the zero-digit subset by an AND. Shift it left by s·x for request x. Remove that subset from the input by XOR and shift the rest right by s. A final OR merges all destinations. The positive digit condition prevents a right shift across the beginning of the field.

The proof uses set semantics. Distinct incoming paths may merge at one destination. The method would need further annotations to retain path multiplicity or the shortest witness itself.

[MCLaneStudy](../Experiments/MCLaneStudy.lean) records the checks in [MCLane](Data/MCLane.csv). Reproduce with `lake exe BrotliJointStudy MCLane | cmp - Research/Data/MCLane.csv`.

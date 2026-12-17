# Change a run of mixed-radix coordinates in place

[MixedRadixStep](../RCompress/Formats/Brotli/Segmentation/MixedRadixStep.lean) factors a packed code into the low residue below the current stride, the current digit and the untouched high quotient. Replacing a zero digit by the request or decrementing a positive digit cannot cross the stride boundary. The induction advances to the next digit while preserving the changed low part.

The same invariant handles either component of the paired transition, including the inner radix-three field and the outer radix-four block. It does not assume a power-of-two radix.

[MCInsertStudy](../Experiments/MCInsertStudy.lean) records the checks in [MCInsert](Data/MCInsert.csv). Reproduce with `lake exe BrotliJointStudy MCInsert | cmp - Research/Data/MCInsert.csv`.

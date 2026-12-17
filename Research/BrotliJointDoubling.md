# Construct periodic masks by doubling

[WordCensus](../RCompress/Formats/Brotli/Segmentation/WordCensus.lean) obtains the lower half once, copies it into the second half by a shift and OR, then includes an additional period for an odd count. The proof uses the exact concatenation identity for stripes.

Each level manipulates wider integers on the return path. The depth theorem counts dependent construction levels. Memory movement and full-integer costs vary with the pattern size. A fixed decoder may generate its masks offline.

[MCTallyStudy](../Experiments/MCTallyStudy.lean) records the checks in [MCTally](Data/MCTally.csv). Reproduce with `lake exe BrotliPhasesStudy MCTally | cmp - Research/Data/MCTally.csv`.

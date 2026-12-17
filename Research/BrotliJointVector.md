# Fuse the seven coordinate transfers

[WholeDigitPass](../RCompress/Formats/Brotli/Segmentation/WholeDigitPass.lean) executes three digit transfers at radix three and four at radix four. The mapping proof composes exact images through the seven passes and handles collisions by existential predecessors.

The experiment in [MCVec](Data/MCVec.csv) from [MCVecStudy](../Experiments/MCVecStudy.lean) also compares empty, sparse and structured subsets. The fixed seven-pass count concerns full bitsets. The cost of operating on each 6,912-bit value is machine dependent. Reproduce with `lake exe BrotliJointStudy MCVec | cmp - Research/Data/MCVec.csv`.

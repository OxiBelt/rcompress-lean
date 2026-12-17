# Integrate the engine into the complete stream reader

[JointExecution](../RCompress/Formats/Brotli/Segmentation/JointExecution.lean) delegates distances in the history and LZ-prefix regions to the previous interpreter. For the static branch it resolves the context order and calls the verified replacement. Substitution through command execution and decodeWith then establishes the full grammar equivalence.

Bit flips can produce valid streams, so the comparison uses equality of returned bytes or rejection. The formal equality covers arbitrary inputs within the established stream model. The experimental scope in [MDReplay](Data/MDReplay.csv) from [MDReplayStudy](../Experiments/MDReplayStudy.lean) consists of ordinary built-in and Shared shift singleton streams. Reproduce with `lake exe BrotliLanesStudy MDReplay | cmp - Research/Data/MDReplay.csv`.

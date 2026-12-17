# Decode mixed Zstandard frame series

[ScheduledFile](../RCompress/Algorithms/Reservation/ScheduledFile.lean) keeps the nonempty-input gate and the complete series parser. Concatenation passes residual credit between frames. Each standard frame starts fresh history and independently selects its dictionary. A skippable frame consumes input with no output charge. A join requires credit for the sum of the actual outputs.

The API materializes the frame list and final output. Only the ring component has a scheduled storage bound. [NZFileStudy](../Experiments/NZFileStudy.lean) cross-checks complete expected answers and scalar answers including mixed sequences, skip-only files, truncation and trailing bytes in [NZFile](Data/NZFile.csv). Reproduce with `lake exe ScheduledFrameStudy NZFile | cmp - Research/Data/NZFile.csv`.

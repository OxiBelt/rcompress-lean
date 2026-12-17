# Preserve gzip and zlib around the compact DEFLATE reader

[CompactWrapper](../RCompress/Algorithms/Reservation/CompactWrapper.lean) binds the parameterized raw parser to gzip header and trailer validation, residual credit between members, zlib preset resolution and Adler-32 checking. Only the history delivery path has changed. Reuse requires the same full-window and preset interpretations as the surrounding reader.

[OCWrapStudy](../Experiments/OCWrapStudy.lean) replays the existing independent gzip and zlib fixtures and the extracted DEFLATE payloads across three strategies and four batch widths in [OCWrap](Data/OCWrap.csv). It flips the last trailer byte and checks both concatenation and recovery of untouched suffixes. A future port should measure the prevalence of oversize nonterminal token groups separately for each wrapper and advertised window. Reproduce with `lake exe CompactCodecStudy OCWrap | cmp - Research/Data/OCWrap.csv`.

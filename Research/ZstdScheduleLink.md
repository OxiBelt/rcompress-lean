# Splitting a route at any block boundary

[ShiftedMarks](../RCompress/Formats/Zstd/Templates/Schedule/ShiftedMarks.lean) defines the exit state by the last marked action, falling back to the entering state if there is none. Joining a prefix and suffix adds the suffix length to each prefix mark. Suffix marks keep their own countdown. The count ranges are disjoint.

The proof decomposes any optimal rival as well as generated schedules. That is necessary to compare prices when a batch boundary changes which predecessor a suffix sees. Translation is a specification operation. An incremental implementation does not need the future count before writing the current batch.

[KQShiftStudy](../KQShiftStudy.lean) verifies order, total marks and inherited state in [KQShift](Data/KQShift.csv). Reproduce with `lake exe KQShiftStudy | cmp - Research/Data/KQShift.csv`.

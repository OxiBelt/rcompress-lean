# Schedule a standard frame under arbitrary policy

[ScheduledSingle](../RCompress/Algorithms/Reservation/ScheduledSingle.lean) composes early rejection, size tightening and scheduled replay. The declaration determines the allowance only after the admission check. Window policy and dictionary resolution still precede block execution. Both the original length predicate and content checksum predicate remain in the return path. A skippable frame contributes an empty output.

The result is parametric in policy and strategy. It does not establish which external dictionary the application meant. [NZFrameStudy](../Experiments/NZFrameStudy.lean) tests malformed and absent checksum fields, missing IDs, sizes and window boundaries in [NZFrame](Data/NZFrame.csv). These are frame-level fixtures independent of wire parsing. Reproduce with `lake exe ScheduledFrameStudy NZFrame | cmp - Research/Data/NZFrame.csv`.

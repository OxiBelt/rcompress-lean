# Grow to the requested window at each cut

[BorrowedFlush](../RCompress/Algorithms/Seeds/BorrowedFlush.lean) uses the requested window during draining. Growing snapshots may append, clip before appending, rotate in place when full or discard the whole prior base for a sufficiently large chunk. A release into the old ring capacity cannot grow. It drops the only literal on the empty-base witness.

[NEFlushStudy](../Experiments/NEFlushStudy.lean) reconstructs chronological history after every cut and checks exactly which cases lose bytes with the fixed-capacity release. [NEFlush](Data/NEFlush.csv) varies output from empty through w+2. Always pass the policy through a compact cut. The older release remains correct when the full-capacity invariant holds. Reproduce with `lake exe SeedReplayStudy NEFlush | cmp - Research/Data/NEFlush.csv`.

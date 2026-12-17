# Direct widening without a temporary history list

[ScatterRestore](../RCompress/Algorithms/Reservation/ScatterRestore.lean) constructs a single destination with Array.ofFn. Slot i below the old used count reads distance used−i, so the bytes are oldest first. All remaining slots are zero. The new cursor is the old used count and the same count is still available for lookup. The proof needs the entire preceding history to fit in the old allocation. A suffix of a history already discarded by a smaller ring cannot be recovered in this way.

[NWCopyStudy](../Experiments/NWCopyStudy.lean) varies the prior ring orientation and checks both distance reads and padding in [NWCopy](Data/NWCopy.csv). The count of logical writes is exactly the size of the new destination. Memory allocation and move behavior of the host runtime need independent validation. Reproduce with `lake exe ReservedRingStudy NWCopy | cmp - Research/Data/NWCopy.csv`.

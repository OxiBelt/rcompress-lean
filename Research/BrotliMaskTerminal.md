# Checking a rank at its terminal residual

[DeferredRejection](../RCompress/Formats/Brotli/Snapshots/DeferredRejection.lean) defers the check of the last branch at each level. The remainder reaches the one-element empty language, which accepts only zero. By induction the child computation rejects every residual beyond its own mass. Thus it meets the consumer contract, and the parent may eliminate its final comparison.

The instrumented decoder returns a result and a read count. It never emits the partially determined mask on failure. In a future implementation, avoid exposing speculative bytes until the terminal check succeeds. An oversized input can now travel all the way to the end, so account for rejection separately.

[MJSkipStudy](../Experiments/MJSkipStudy.lean) compares full results to ordinary unranking for all short rank spaces and deterministic samples at larger lengths. The invalid set in [MJSkip](Data/MJSkip.csv) includes the boundary, its successor, twice the boundary and the largest UInt64 for each length and state. Reproduce with `lake exe MaskPeakStudy MJSkip | cmp - Research/Data/MJSkip.csv`.

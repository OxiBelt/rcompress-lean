# Two reads for each byte after the first

[ClosedInverse](../RCompress/Formats/Brotli/Snapshots/ClosedInverse.lean) checks the complete twelve-entry row at length four. Thereafter each step adds two. Short words with pending continuations need the actual boundary table. The fresh state also obeys the simple expression at lengths zero through three.

The all-input theorem bounds the deferred decoder on arbitrary natural indices. A witness constructed from legal bytes realizes the same bound, so it cannot be lowered as a uniform maximum for this ordered decoder. Invalid inputs may have a smaller exact cost. Count integer arithmetic, state updates and output assembly separately in any later implementation.

[MJUpperStudy](../Experiments/MJUpperStudy.lean) cross-checks the recurrence against the formula, replays extremal words and submits the largest UInt64 as an invalid index in [MJUpper](Data/MJUpper.csv). The maximum column is the highest of the twelve conditioned values. Reproduce with `lake exe MaskCostStudy MJUpper | cmp - Research/Data/MJUpper.csv`.

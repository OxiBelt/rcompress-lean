# Only active rows are physically patched

[CandidatePatch](../RCompress/Formats/Zstd/Templates/Schedule/CandidatePatch.lean) constructs a list of pairs (origin, ticket) from the old profile, then applies bounded array updates. The repeated-key proof relies on all writes for one key being computed by the same function at the same snapshot. It is not a rule for arbitrary conflicting writes.

A candidate implementation can build a short list of edits before publication, or stream through distinct origins after saving the old common ticket. Count edits separately from the cost of copying a shared array in a functional runtime.

[KQIndexStudy](../KQIndexStudy.lean) deliberately writes each selected key in both directions and compares the entire resulting array in [KQIndex](Data/KQIndex.csv). Reproduce with `lake exe KQIndexStudy | cmp - Research/Data/KQIndex.csv`.

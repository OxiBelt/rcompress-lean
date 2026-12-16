# A four-byte word without a one-step inverse

[InverseLimits](../RCompress/Formats/Brotli/Scalars/InverseLimits.lean) uses the octets 240, 0, 0, 0. All follower high bits are deliberately zero. The word exposes the full 21-bit arithmetic without depending on any character decoder. After a single −32768, undoing the shift would require +32768, which is just outside the positive field range.

There is a legal two-operation repair, +32767 followed by +1. The negative result is stronger than a failed guess. The exact inverse oracle excludes every one-step witness. These are algebraic transformations of dictionary content, with no new sequence syntax assumed.

[LSCounterStudy](../LSCounterStudy.lean) records the checks in [LSCounter](Data/LSCounter.csv). Reproduce with `lake exe LSCounterStudy | cmp - Research/Data/LSCounter.csv`.

# Prove exact stream behavior around the output limit

[NibbleBlock](../RCompress/Formats/Deflate/Coupled/NibbleBlock.lean) compares a successful earlier read with the known result
at a larger limit. The stream relation is independent of budget,
so a hypothetical shorter successful output could also be read
at the larger limit. Determinism excludes it. This proves the
failure result for an undersized budget.

The compact header occupies 88 bits. A single byte contributes
one more literal code and one end marker for exactly 96 bits.
This preserves the global dynamic byte minimum even on the late
positions where a shorter unaligned spelling exists.

[KNFrameStudy](../KNFrameStudy.lean) varies follower bytes, limits and the parity of the
source. [KNFrame](Data/KNFrame.csv) retains both stream and strict decisions.
Use a suffix-returning interface inside wrappers. Reproduce with `lake exe KNFrameStudy | cmp - Research/Data/KNFrame.csv`.

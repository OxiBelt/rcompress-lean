# Group arbitrary independent symbol pairs

[NibbleLanes](../RCompress/Formats/Deflate/Coupled/NibbleLanes.lean) defines one lane over a pair of literal bytes.
For a complete pair, subtract the origin, reverse each
four-bit code and combine. The lane has no carry into the
next payload byte. Arbitrary regrouping of consecutive pairs
is legal. Preserve order across batches.

For an even source, finish with the end marker in the first
half and zero in the second. For an odd source, combine the
last literal and the terminator. A batch must not consume a
dangling literal or treat the terminator as a data index.

[KNLanesStudy](../KNLanesStudy.lean) compares widths 1, 2, 3, 4, 8, 13, 16, 32 and 64.
[KNLanes](Data/KNLanes.csv) includes nondivisible groups. The model establishes
semantic independence of full pairs. Shuffle cost, instruction
selection, detection of the first terminal lane and vector
memory accesses still require separate work. Reproduce with `lake exe KNLanesStudy | cmp - Research/Data/KNLanes.csv`.

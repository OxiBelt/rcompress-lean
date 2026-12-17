# Restore a minimum-size ordinary replay base

[SparseCheckpoint](../RCompress/Algorithms/Checkpoint/SparseCheckpoint.lean) initializes the smallest sufficient reversed address space, scatters the retained values and reverses back to chronological order. Unreferred positions receive zero. The theorem uses independence of distinct in-bounds writes, not any promise that omitted bytes were zero. The length is adequate for the current copy and gives exactly the original visible residual length.

[NFRestoreStudy](../Experiments/NFRestoreStudy.lean) contrasts 6,939 key bytes with 9,921 base slots across the controls in [NFRestore](Data/NFRestore.csv). Each individual modification of a recorded coordinate changes the paired result. A future implementation should validate lengths before scattering. Memory planning must budget the ordinary base separately from the compact key. Reproduce with `lake exe CheckpointKeysStudy NFRestore | cmp - Research/Data/NFRestore.csv`.

# Gather by backwards index without reversing the entire input

[IndexedCheckpoint](../RCompress/Algorithms/Checkpoint/IndexedCheckpoint.lean) builds the route from a validated span. It addresses the chronological source directly at n−1−j. The proof that j is inside the array comes from the trace's initial extent and the clipped suffix length, so a fallback value from a missing slot cannot masquerade as a real byte. The positions are unique.

[NFReadStudy](../Experiments/NFReadStudy.lean) compares the direct array gather with list reversal, set construction and replay in [NFRead](Data/NFRead.csv). The dense prefix is in newest-first order. A production implementation can use reverse traversal without an address array for it. The prototype materializes positions for ease of checking. Larger output budgets do not authorize out-of-range history reads. Reproduce with `lake exe CheckpointScanStudy NFRead | cmp - Research/Data/NFRead.csv`.

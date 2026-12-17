# Every physical mask order is reachable

[StableAddress](../RCompress/Formats/Brotli/Snapshots/Order/StableAddress.lean) labels each mask by its position in a duplicate-free base table. A permutation of those positions is mapped back by indexing the original table. Searching for any live value in the rearranged table yields exactly the new position of its old identifier. The proof also gives a constructive inverse from a proposed physical arrangement to its numeric permutation.

The table is built over distinct paired flags within a source row. Word positions may repeat the same mask and still refer to different source bytes. Preserve the positions in the original word list. Only the internal numbering of mask representatives changes.

[MNWireStudy](../Experiments/MNWireStudy.lean) uses multiple appearances of each synthetic mask and reverses some source subsequences in [MNWire](Data/MNWire.csv). Rebuilding the labels and table together recovers each input value. Reproduce with `lake exe OrderPhysicalStudy MNWire | cmp - Research/Data/MNWire.csv`.

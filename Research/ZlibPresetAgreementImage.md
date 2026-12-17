# A frozen identifier and bounded history image

[CompactHistory](../RCompress/Formats/Zlib/Preset/CompactHistory.lean) computes the checksum once before discarding any prefix. It stores the bounded history in reverse observation order to make the next compared byte a head access. A requested chronological suffix is obtained by taking the corresponding prefix and reversing it. The proof uses suffix nesting.

Logical payload is four identifier bytes and at most 32,768 history bytes before the score, lengths and container overhead. A linked list can cost substantially more. A future implementation can use a contiguous suffix and reverse indices, with the same observation order.

[NBStorageStudy](../Experiments/NBStorageStudy.lean) checks twelve requested extents for each member of every equal-ID pair. [NBStorage](Data/NBStorage.csv) also compares the full and cached pair codes. Reproduce with `lake exe PresetGroupStudy NBStorage | cmp - Research/Data/NBStorage.csv`.

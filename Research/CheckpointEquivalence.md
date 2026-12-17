# Exactly classify successful observations by key

[BoundaryKey](../RCompress/Algorithms/Checkpoint/BoundaryKey.lean) relates equality of visible chronological suffixes to optional byte lookups in reversed history. Adequate extent turns every recorded lookup into a present value. The shape premise distinguishes a short history from a longer history containing additional data. In particular, zero filling does not represent absence.

[NFKeysStudy](../Experiments/NFKeysStudy.lean) increments each byte modulo 256 in turn for six block forms, eight source lengths and nine reaches. [NFKeys](Data/NFKeys.csv) counts observable changes using the scalar specification. The proof is for arbitrary value assignments and includes simultaneous changes. A separate theorem accounts for histories of varying length. Reproduce with `lake exe CheckpointKeysStudy NFKeys | cmp - Research/Data/NFKeys.csv`.

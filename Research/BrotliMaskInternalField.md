# An exact internal rank field

[MaskSerialization](../RCompress/Formats/Brotli/Snapshots/MaskSerialization.lean) encodes the fresh-state rank into exactly the number of little-endian bits required by the count. The scalar reference on flags and the ordinal inverse establish the round trip. The field belongs solely to cache metadata. No Brotli or Shared Brotli wire spelling changes.

The reader verifies the supplied length against the expected field width. The terminal residual check rejects unused ordinals. At source lengths zero and one the rank width is zero, so an empty field is required. The word length remains separate metadata. A future port can precompute all 32 widths once.

[MJStoreStudy](../Experiments/MJStoreStudy.lean) exhausts every field up to width fourteen and probes endpoints above that. In [MJStore](Data/MJStore.csv), the candidate equal to the count is first projected to the actual field width, so at a power-of-two boundary this probe wraps to zero. Classification uses the encoded field value. Reproduce with `lake exe MaskCostStudy MJStore | cmp - Research/Data/MJStore.csv`.

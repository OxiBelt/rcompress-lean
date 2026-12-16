# Factor common whole-byte metadata

[NibbleCache](../RCompress/Formats/Deflate/Coupled/NibbleCache.lean) packs only the complete bytes of the metadata prefix.
For each tier, divide its bit length including the framing
by eight and round down. For each origin keep the bytes
after that cut in the already packed lead. Reconstruct by
concatenation. Any partial byte stays in the per-origin tail.

The proof uses the take and drop laws on unpacked bytes.
Exactly 33 shared bytes and 1,406 private bytes suffice for
the full catalogue. This excludes pointers, indexes, padding
between records and code. The direct alternative has 3,030
wire bytes. With implicit origin indexing the sizes are
reproducible without a native ABI.

[KNLookupStudy](../KNLookupStudy.lean) checks each reconstruction. [KNLookup](Data/KNLookup.csv) shows the storage
breakdown and the number of windows per tier. Reproduce with `lake exe KNLookupStudy | cmp - Research/Data/KNLookup.csv`.

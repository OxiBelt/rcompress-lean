# Write the lead and pairs directly into an array

[NibbleStore](../RCompress/Formats/Deflate/Coupled/NibbleStore.lean) uses the [163-byte image](DeflateNibbleSeeds.md) for
the initial whole-byte lead. The scalar tail recursion adds
one byte for each complete pair and one terminal byte. There
are floor(n / 2) complete pairs. An implementation can reserve
the exact output count before writing. The array API does
not guarantee in-place mutation or a particular allocator.

With a supplied eligible origin, the writer uses constant
auxiliary control state and O(n) primitive pair operations
in this abstraction. Counting materialized output adds
O(n) bytes. Validate eligibility before the unchecked
relative-index arithmetic. [KNStoreStudy](../KNStoreStudy.lean) checks source lengths
up to 65,536 in [KNStore](Data/KNStore.csv). The raw DEFLATE and wrapper output
limits remain part of the decoder API. Reproduce with `lake exe KNStoreStudy | cmp - Research/Data/KNStore.csv`.

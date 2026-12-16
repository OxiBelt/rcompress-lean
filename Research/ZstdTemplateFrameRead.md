# Keeping the HTTP and dictionary policies intact

[FrameDecode](../RCompress/Formats/Zstd/Templates/FrameDecode.lean) reuses the window check, dictionary lookup, initial tracks, content-length predicate and checksum. The only substitution in the standard branch is the proved bounded block recursion. The skippable branch still produces an empty output.

The HTTP profile experiment includes window values one below, at and one above 8 MiB. It also varies an unavailable dictionary identifier, a supplied checksum, incorrect lengths and absent lengths. These are tests on frame values. A parsed value need not have that exact window representable in every header layout.

[KPValidStudy](../KPValidStudy.lean) uses 2³² for the absent checksum and 256 for absent content size in [KPValid](Data/KPValid.csv). Reproduce with `lake exe KPValidStudy | cmp - Research/Data/KPValid.csv`.

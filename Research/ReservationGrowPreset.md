# Bind scheduled history to serialized Shared Brotli dictionaries

[GrowingShared](../RCompress/Algorithms/Reservation/GrowingShared.lean) parses the supplied file with its own size flag, compiles its source tables, then enables Shared Brotli stream syntax. Keep the immutable prefix and static maps outside the scheduled output ring. An invalid record fails before use. Valid dictionary serialization followed by parsing selects the same compiled sources.

[OASharedStudy](../Experiments/OASharedStudy.lean) uses a 129-byte prefix and two custom word lists, including context selection and transformed results. Crossing outputs are computed directly from the prefix and the first three decoded bytes. [OAShared](Data/OAShared.csv) records checks at every byte split. These Lean-generated fixtures do not establish agreement with a particular external container implementation. Reproduce with `lake exe GrowingStreamStudy OAShared | cmp - Research/Data/OAShared.csv`.

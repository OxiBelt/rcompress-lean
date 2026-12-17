# Reading one payload from a frozen preset

[CachedPayload](../RCompress/Formats/Zlib/Preset/CachedPayload.lean) uses the precomputed reverse history to reconstruct just the advertised suffix. The raw reader must leave exactly four bytes equal to the output Adler-32. Equality to the full preset interpretation follows from retaining a suffix of a suffix.

The operation skips hashing the original dictionary again. Preparing the image still hashes the original bytes. Reversing a linked list to expose a short window is a reference implementation cost. A future array implementation can keep the most recent data contiguous and use a range view.

[NCImageStudy](../Experiments/NCImageStudy.lean) exercises minimum and maximum windows and changes both data length and trailer shape. See [NCImage](Data/NCImage.csv). Reproduce with `lake exe CatalogueReferenceStudy NCImage | cmp - Research/Data/NCImage.csv`.

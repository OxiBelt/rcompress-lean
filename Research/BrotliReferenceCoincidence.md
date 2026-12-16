# Near the floor every resolved dictionary is identical

[UniqueTables](../RCompress/Formats/Brotli/Reference/UniqueTables.lean) uses an additive cost inequality for distinct stored components. If two selected word lists differed, both full charges would occur in the file. The same argument applies to the two selected recipe banks. This forces equality of all resolved dictionaries, including after context-based promotion.

The equality is on the expanded source used by the copy operation. It does not require that the file lack tiny unused components. Nor does it assume that numeric binding indices are pairwise distinct.

[LVUniqueStudy](../LVUniqueStudy.lean) records the checks in [LVUnique](Data/LVUnique.csv). Reproduce with `lake exe LVUniqueStudy | cmp - Research/Data/LVUnique.csv`.

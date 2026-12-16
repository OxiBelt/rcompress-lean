# Specify ShiftFirst and ShiftAll by paired partitions

[WordRelation](../RCompress/Formats/Brotli/Scalars/WordRelation.lean) combines Partition and Changes through an inductive Effects relation. The stop constructor consumes the first group even when its modulus is one. It is an error to search for a later mutable unit. For instance, a leading 128 followed by 65 stays unchanged under ShiftFirst with parameter one. ShiftAll increments the second byte.

The relation is meaningful for arbitrary displacements. A wire encoder will additionally have to prove representability of its chosen one.

[LSPiecesStudy](../LSPiecesStudy.lean) records the checks in [LSPieces](Data/LSPieces.csv). Reproduce with `lake exe LSPiecesStudy | cmp - Research/Data/LSPieces.csv`.

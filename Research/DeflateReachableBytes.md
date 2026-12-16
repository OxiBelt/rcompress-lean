# Exactly eighty bytes admit a twelve-byte spelling

[ReachableBytes](../RCompress/Formats/Deflate/Coupled/ReachableBytes.lean) proves `twelve` against the independent
[single-block spelling predicate](DeflateCoupledWitness.md).
The [exclusion proof](DeflateBudgetBand.md) supplies necessity.
The five [sparse headers](DeflateSparseCatalogue.md) and one
[late header](DeflateLateLiterals.md) give sufficiency.

A selector can compare the literal with the interval boundaries.
Its unconditional function has a default on gaps. Require the
region predicate before emitting a chosen header. The universal
92-bit lower bound means a successful choice cannot round below
12 bytes. [KCEarlyStudy](../KCEarlyStudy.lean) checks every input and lists overlap counts
in [KCEarly](Data/KCEarly.csv). The bit prices within a byte tie may differ. Reproduce with `lake exe KCEarlyStudy | cmp - Research/Data/KCEarly.csv`.

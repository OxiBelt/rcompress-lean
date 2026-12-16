# Derive a local constraint from exact byte images

[FieldConstraint](../RCompress/Formats/Brotli/Scalars/FieldConstraint.lean) rejects different shapes, including different retained fragments in the passthrough case. For equal shapes the difference of the two values modulo the source width is the unique necessary residue. The signed mask compiler then makes this test exact.

At true group boundaries each side supplies at most four bytes. Compare the complete fixed fields, including follower high bits. A payload-only comparison would accept changes outside the permitted action.

[LTUnitStudy](../LTUnitStudy.lean) records the checks in [LTUnit](Data/LTUnit.csv). Reproduce with `lake exe LTUnitStudy | cmp - Research/Data/LTUnit.csv`.

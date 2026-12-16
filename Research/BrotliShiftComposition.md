# Compose shifts without losing the sign

[ModularComposition](../RCompress/Formats/Brotli/Scalars/ModularComposition.lean) uses the stable partition to reduce composition to a group calculation. The mode must be the same in both calls. The equation is valid even if the composite displacement cannot be named by a single recipe.

For a four-byte group, 32767 followed by 1 adds 32768. A 16-bit field holding 32768 describes −32768 instead. The 65536 difference is visible modulo 2097152. Keep the wider sum through reduction and check the final field's signed range. [LSGroupStudy](../LSGroupStudy.lean) preserves failures of the narrow alternative in [LSGroup](Data/LSGroup.csv). Reproduce with `lake exe LSGroupStudy | cmp - Research/Data/LSGroup.csv`.

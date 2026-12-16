# Locate the only three-byte target inside a full bank

[CompiledSlots](../RCompress/Formats/Brotli/Reference/CompiledSlots.lean) unfolds the actual dictionary lookup with the concrete word and recipe theorems. Any earlier rank preserves four bytes. At rank 254 the modified bank shortens all words, but the only three-byte result containing 65 comes from the very last word. Other allowed base lengths have no slots.

An alias search that considers only output length would classify all zero words at the last rank as potential matches. Value equality is essential for the unique-hit argument.

[LVCompileStudy](../LVCompileStudy.lean) records the checks in [LVCompile](Data/LVCompile.csv). Reproduce with `lake exe LVCompileStudy | cmp - Research/Data/LVCompile.csv`.

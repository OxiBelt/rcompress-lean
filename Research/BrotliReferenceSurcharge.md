# A 64-byte saving independent of prefix representation

[ContextCharge](../RCompress/Formats/Brotli/Reference/ContextCharge.lean) preserves the number of binding pairs. A present context section requires an explicit binding list and exactly 64 context octets. The flag remains in the shortened file with its value cleared. The proof factors out all other bytes including the supplied length field.

A size comparison using canonical reserialization alone would mix the context saving with possible removal of redundant integer groups. The result separates those two effects. A file with no custom tables and no binding section stays identical.

[LVClearStudy](../LVClearStudy.lean) records the checks in [LVClear](Data/LVClear.csv). Reproduce with `lake exe LVClearStudy | cmp - Research/Data/LVClear.csv`.

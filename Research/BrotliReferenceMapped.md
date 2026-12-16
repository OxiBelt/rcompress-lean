# Achieve both bounds with a nonconstant map

[SharpContext](../RCompress/Formats/Brotli/Reference/SharpContext.lean) uses the repeated bank and the distinguished terminal bank. For the first reference, promotion of binding zero leaves the order intact. Exact pricing supplies the conditional equality. The second file gives different binding orders when a later context value is used.

The construction demonstrates why testing only context-zero round trips is insufficient for a general stream rewrite. The nonconstant selection array can represent behavior invisible to the singleton.

[LVEqualStudy](../LVEqualStudy.lean) records the checks in [LVEqual](Data/LVEqual.csv). Reproduce with `lake exe LVEqualStudy | cmp - Research/Data/LVEqual.csv`.

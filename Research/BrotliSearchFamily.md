# Factor transforms by affix, action and output extent

[OperationClass](../RCompress/Formats/Shared/Search/OperationClass.lean) assigns one family to each fixed operation and one moving family per shift mode. A class also contains both exact affixes. Shifts within the 16-bit range share the mode with their peers. A larger parameter in an arbitrary Lean action falls back to the entire fixed action. This keeps the factorization total without broadening the wire grammar.

Use the class extent to reject impossible output lengths before an expensive query. Omissions saturate at length zero, which still permits nonempty affixes to produce output.

[LWClassStudy](../Experiments/LWClassStudy.lean) records the checks in [LWClass](Data/LWClass.csv). Reproduce with `lake exe BrotliSearchStudy LWClass | cmp - Research/Data/LWClass.csv`.

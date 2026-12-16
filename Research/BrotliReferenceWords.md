# A compact full word list with one distinguished position

[CompactData](../RCompress/Formats/Brotli/Reference/CompactData.lean) stores depth 15 in the first width field and zeros in the remaining 27. It supplies 131,068 zero octets followed by [65,65,65,65]. The slice theorem proves the lookup for every in-range index by the offset formula, without evaluating all those bytes inside a proof.

The repetitions deliberately maximize address capacity with little descriptive complexity. The wire data still includes every zero byte. This fixture tests the address model, independently of whether it would be a useful natural dictionary.

[LVDataStudy](../LVDataStudy.lean) records the checks in [LVData](Data/LVData.csv). Reproduce with `lake exe LVDataStudy | cmp - Research/Data/LVData.csv`.

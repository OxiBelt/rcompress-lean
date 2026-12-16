# Preserve execution for the selected reference context

[OneContext](../RCompress/Formats/Brotli/Reference/OneContext.lean) keeps the local history, recent cache and LZ bytes unchanged. Static copies see exactly the selected list. This covers the output budget check as well as the byte value, and equality of the prefix length preserves the numeric address attached to each ID.

For an implementation reading an unchanged stream, certify the context of each affected reference before applying the transformation. The singleton grammar always requests context zero. The copy theorem by itself does not license replacing a dictionary for streams that depend on several orders.

[LVOmitStudy](../LVOmitStudy.lean) records the checks in [LVOmit](Data/LVOmit.csv). Reproduce with `lake exe LVOmitStudy | cmp - Research/Data/LVOmit.csv`.

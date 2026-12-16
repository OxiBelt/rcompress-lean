# A dense code for 67,714 residual sets

[StateCode](../RCompress/Formats/Brotli/Scalars/StateCode.lean) assigns 0 to reject and 1 to any. The low-seven, low-eleven and fixed-field ranges start at 2, 130 and 2178 respectively. The last index is 67713. Encode by adding the offset and decode by comparing against the next range.

A dense state ordinal can index a table or fit a wider machine register. The bit count refers to the information capacity of the finite type. It does not measure a Lean object's footprint or imply that packing multiple states into unaligned fields helps an implementation.

[LTClosedStudy](../LTClosedStudy.lean) records the checks in [LTClosed](Data/LTClosed.csv). Reproduce with `lake exe LTClosedStudy | cmp - Research/Data/LTClosed.csv`.

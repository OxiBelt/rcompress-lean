# Read the singleton preamble back through the grammar

[UniformHeader](../RCompress/Formats/Brotli/Reference/UniformHeader.lean) proves readback by composing the control parser, singleton code parser, category initialization and active-distance guard. Equality of the coding records lets the next proof reason about the command independently.

The negative probes include positions at the restricted end of the extended alphabet. They exercise an important distinction between a tag fitting the physical field and a tag permitted in an active code. The positive theorem requires a valid choice and does not claim arbitrary damaged streams must fail.

[LUCodingStudy](../LUCodingStudy.lean) records the checks in [LUCoding](Data/LUCoding.csv). Reproduce with `lake exe LUCodingStudy | cmp - Research/Data/LUCoding.csv`.

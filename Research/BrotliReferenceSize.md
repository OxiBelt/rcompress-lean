# An exact price for the packed payload

[ExactLength](../RCompress/Formats/Brotli/Reference/ExactLength.lean) adds the 20-bit final header to the 43 fixed control and table bits. The varying copy-length tail costs zero bits at lengths 4 through 9, one at 10 through 13, two at 14 through 21 and three at 22 through 31. The transformed size stays in the same final-header width class.

Capacity planning can reserve 19 bytes for this payload language, or 13 for an address known to fit the ordinary profile. A later witness is needed to prove the large bound is actually attained by a valid source file.

[LUBitsStudy](../LUBitsStudy.lean) records the checks in [LUBits](Data/LUBits.csv). Reproduce with `lake exe LUBitsStudy | cmp - Research/Data/LUBits.csv`.

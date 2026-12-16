# Exact admission with ten indexed bytes

[FourCheck](../RCompress/Formats/Zstd/Huffman/Pairs/FourCheck.lean) defines a callback-based checker, then specializes it to a byte array. Require n ≥ 6, a computed jump below 65,536 and the exact computed size before considering the payload. This guards slices of the wrong length even if their accessible bytes happen to match.

Read the first six bytes and the four end positions. Verify the little-endian jump repetitions and marker predicates. The accesses can short-circuit on failure. This is constant probe work for a resident payload, assuming the book and n have already been established.

[KLCheckStudy](../KLCheckStudy.lean) checks mutations as well as short and overlong controls in [KLCheck](Data/KLCheck.csv). Reproduce with `lake exe KLCheckStudy | cmp - Research/Data/KLCheck.csv`.

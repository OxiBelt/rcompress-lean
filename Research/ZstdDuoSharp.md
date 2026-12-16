# A sharp terminal counterexample in an eight-byte book

[CompleteCost](../RCompress/Formats/Zstd/Huffman/Alternating/CompleteCost.lean) closes the failure direction by contradiction with the replacement theorem. Its concrete pair of witnesses is kernel checked. Both use identical counts and the same sixteen explicit weights. Their two-state payloads in decimal are

- 80 250 67 233 139
- 67 233 15 165 47 2

Add two count bytes and one tag. The resulting difference is one byte, realizing the upper bound. This is a fixed-table example, unrelated to whether another distribution can win at this origin. Use both witnesses to test a decoder. A writer should choose the shorter one.

[KMCountStudy](../KMCountStudy.lean) appends the same literal stream after both headers and checks the exact unread extent in [KMCount](Data/KMCount.csv). Reproduce with `lake exe KMCountStudy | cmp - Research/Data/KMCount.csv`.

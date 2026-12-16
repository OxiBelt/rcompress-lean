# Full literal-section substitution

[LiteralReader](../RCompress/Formats/Zstd/Huffman/Pairs/LiteralReader.lean) reads the general header and cuts its advertised extent. Raw and run-length behavior stays intact. Fresh compressed data first supplies the tree, whereas treeless data requires the stored one. Both use the same stream dispatch. A failed attempt must not publish a new book or consume a caller's suffix.

This substitution proves the format-facing reader contract, including malformed inputs and non-flat books. It does not imply that every book benefits from pair decoding. Retain the generic path and keep book identity across eligible subsequent blocks.

[KLLiteralStudy](../KLLiteralStudy.lean) generates fresh sections using direct weights within their legal range and retains a three-byte sentinel in [KLLiteral](Data/KLLiteral.csv). Reproduce with `lake exe KLLiteralStudy | cmp - Research/Data/KLLiteral.csv`.

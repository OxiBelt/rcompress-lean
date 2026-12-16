# Finding Shared Brotli shift boundaries

[ScalarLead](../RCompress/Formats/Brotli/Scalars/ScalarLead.lean) starts an independent byte model of [RFC 9841 §3.1.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.1.1). A 0xxxxxxx leader owns seven variable bits. Prefixes 110, 1110 and 11110 request two, three and four bytes. Other starting bytes request one unchanged byte. The distinction matters when applying ShiftFirst, since skipping a leader still exhausts the first unit.

A small lookup can return both width and variable-bit count. Never reuse an unqualified [Brotli Ferment](https://www.rfc-editor.org/rfc/rfc7932.html#section-8) width table here. On F0 through F7 the shift consumes four positions and on F8 through FF only one. Ferment requests three throughout this interval. [LSHeadStudy](../LSHeadStudy.lean) compares all 256 decisions in [LSHead](Data/LSHead.csv). Reproduce with `lake exe LSHeadStudy | cmp - Research/Data/LSHead.csv`.

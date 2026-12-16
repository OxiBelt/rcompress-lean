# Sharp thresholds against stored and fixed literals

[WindowFrontier](../RCompress/Formats/Deflate/Coupled/WindowFrontier.lean) compares exact bytes including final padding.
For n source bytes and t of them at least 144, the fixed block
occupies n + floor((17 + t) / 8). The 17 accounts for the
three block bits, the seven-bit end code and rounding.
The ninth bit of each high literal follows
[RFC 1951 §3.2.6](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.6).

Pair output has length h + floor(n / 2) + 1 with lead h in
11 through 13. Stored output includes five bytes per block
and at least one block. Apply 0 ≤ t ≤ n and compare the exact
integer expressions.

| Length | Repeated byte | Pair bytes | Competitor |
|---:|---:|---:|---|
| 15 | 241 | 19 | Fixed 19 |
| 18 | 48 | 23 | Stored 23 |
| 22 | 48 | 25 | Fixed 24 |
| 24 | 48 | 26 | Fixed 26 |

[KNFrontStudy](../KNFrontStudy.lean) materializes the three wires in [KNFront](Data/KNFront.csv). Repeated-byte
inputs expose the price boundaries particularly clearly.
An actual match finder may compress them far more cheaply.
The comparisons deliberately keep the parse literal-only. Reproduce with `lake exe KNFrontStudy | cmp - Research/Data/KNFront.csv`.

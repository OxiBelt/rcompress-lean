# Doubling lookahead can cost fourteen extra bytes

[NestedLoss](../RCompress/Formats/Zstd/Templates/Schedule/Robust/NestedLoss.lean) constructs consecutive blocks with the following choices. Each narrow block repeats its minimum except for the last byte.

| Chunk | Length | Minimum | Maximum | Paired origins |
|---|---:|---:|---:|---|
| A | 39 | 239 | 254 | 239 |
| X | 2 | 0 | 255 | none |
| B | 39 | 239 | 253 | 238, 239 |
| C | 38 | 238 | 253 | 238 |

Use A, X, B, C, A, X. The first pair leaves table 239 installed. On B then C the two-block policy takes a shared winner ending at 238. Reusing 239 on B and keeping C raw would cost exactly the same. That alternative can reuse 239 on the next A, saving fourteen bytes.

This disproves monotonic improvement under nested horizons for the specified tie order. It does not show that a larger horizon always hurts. [KRNestStudy](../KRNestStudy.lean) checks final bytes and the resulting frame sizes in [KRNest](Data/KRNest.csv). Reproduce with `lake exe KRNestStudy | cmp - Research/Data/KRNest.csv`.

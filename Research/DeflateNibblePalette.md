# Byte-align the payload with five code-length tables

[NibblePalette](../RCompress/Formats/Deflate/Coupled/NibblePalette.lean) uses the combined width grammar of
[RFC 1951 §3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7).
There are 241 zero literal positions, a run of 15 live
literals and a live end symbol, all at width four. Declare
one unused distance slot of width zero. Always include the
three framing bits in the lead length.

| Residual | Origins | Prices for 16, 17, 18, 0, 4 | Fields | Command bits | Lead bytes |
|---|---:|---|---:|---:|---:|
| 0 | 38 | 2, 0, 3, 3, 1 | 12 | 35 | 11 |
| 1 | 4 | 3, 0, 3, 1, 2 | 13 | 40 | 12 |
| 2 | 4 | 3, 0, 3, 2, 1 | 13 | 40 | 12 |
| 3–10 | 32 | 3, 3, 3, 3, 1 | 12 | 43 | 12 |
| Larger | 164 | 2, 0, 2, 2, 2 | 14 | 45 | 13 |

Zero denotes an unused code. Retain declared trailing zero fields.
Trimming them changes the phase. Use three direct fours and two
six-entry repeats for the run. Emit four then zero after the
second gap. For a gap over 148, split at 103. At 139 to 148
take 138 and handle the residue by direct zeros or command 17.
Here the target includes alignment. A shortest general header
might use another phase.

[KNAlignStudy](../KNAlignStudy.lean) emits the actual counts and charges in [KNAlign](Data/KNAlign.csv). Reproduce with `lake exe KNAlignStudy | cmp - Research/Data/KNAlign.csv`.

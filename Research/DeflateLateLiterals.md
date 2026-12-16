# An exact second price near the last literal

[LateLiteral](../RCompress/Formats/Deflate/Coupled/LateLiteral.lean) reuses an end-aligned run of equal widths. With 2^d
active slots, the first index is 257 − 2^d. Width three gives
a header of 84 bits. Width four lowers it to 83. End and data
widths together are 2d. Include three framing bits.

No value from 249 through 254 attains 92. Together with the
93-bit witness that proves exact optimality. At 255 the shorter
catalogue entry wins in bits. Both alternatives round to 12
bytes. The universal lower bound rules out an 11-byte result
for this block class. [KCLateStudy](../KCLateStudy.lean) reports the comparison in [KCLate](Data/KCLate.csv). Reproduce with `lake exe KCLateStudy | cmp - Research/Data/KCLate.csv`.

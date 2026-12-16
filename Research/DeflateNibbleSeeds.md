# Read every lead from a 163-byte image

[NibbleSeeds](../RCompress/Formats/Deflate/Coupled/NibbleSeeds.lean) specifies the following zero-based byte addresses.

| Range | Meaning |
|---|---|
| 0–32 | Five metadata banks starting at 0, 6, 13, 20 and 26 |
| 33–102 | Seven ten-byte records in increasing range order |
| 103–162 | Ten six-byte point records |

The first four octets of a range record are start, stop, low
bit offset and high bit offset. The last six encode an unsigned
little-endian seed. A point record starts with the exceptional
origin and ends in five bytes of little-endian tail. The
classifier computes record numbers, so the point tags and stop
values can also be used to audit the image. Each origin produces
five or six tail bytes, with length determined by the tier.

Keep the arithmetic intermediate wide enough for 48 bits.
Use explicit little-endian reads with their actual widths.
A wider speculative load at the final record would need an
independent storage guarantee. No program text, runtime headers,
alignment padding or auxiliary allocator state is counted.
The membership tests and tier-selection logic are code.

[KNDeriveStudy](../KNDeriveStudy.lean) writes offset, section and value for every image byte
to [KNDerive](Data/KNDerive.csv). To reproduce the port fixture, consume the byte column
in offset order and compare every generated prefix with the
[header hex](DeflateNibbleAffine.md). Reproduce with `lake exe KNDeriveStudy | cmp - Research/Data/KNDerive.csv`.

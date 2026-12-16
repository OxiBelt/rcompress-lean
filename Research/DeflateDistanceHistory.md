# Use every distance price in a legal dynamic block

## A physical witness

Start with one literal zero and 64 copies of length
258 at distance one. There are now 16,513 bytes of
zero history. Emit a length-three copy at the base of
every active distance band of the
[complete extremal book](DeflateDistanceWitness.md).
The final distance is 16,385. [DistanceHistory](../RCompress/Formats/Deflate/Learned/DistanceHistory.lean) proves every
symbol is supported and every reference is legal,
including the overlapping setup copies.

[JHistoryStudy](../JHistoryStudy.lean) checks the full output, refusal one byte
below the required length and the assigned price slot
at each occurrence. The transmitted stream uses 220
bytes and contains 92 tokens plus the end marker.
Reproduce [JHistory](Data/JHistory.csv) with `lake exe JHistoryStudy | cmp - Research/Data/JHistory.csv`.

This demonstrates price diversity in one stream.
The construction does not establish equal desirability
of all distances at a single graph position. That is
a different question involving supported matches,
decoder carry and earlier and later opportunities.

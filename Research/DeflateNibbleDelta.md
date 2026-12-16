# Find arithmetic progressions in header tails

[NibbleDelta](../RCompress/Formats/Deflate/Coupled/NibbleDelta.lean) exploits two variable extra fields in the same script.
Within a range, shifting the alphabet one position increases
the earlier count and decreases the later one. Read the private
tail as a little-endian word. With seed S at origin a and
the two bit offsets l < h, the predicted word at i is

    S − (i − a) (2^h − 2^l).

| Origin range | l | h |
|---|---:|---:|
| 3–10 | 8 | 37 |
| 11–92 | 5 | 37 |
| 93–100 | 8 | 41 |
| 103–138 | 8 | 29 |
| 141–148 | 18 | 37 |
| 149–230 | 14 | 37 |
| 231–238 | 18 | 41 |

At 0, 1, 2, 101, 102, 139, 140, 239, 240 and 241 use the
explicit constants. There the number or kind of commands
changes. Extending the linear rules across those boundaries
would require a new proof.

The range bounds keep products below their seeds and the seeds
below 2^48. [KNDeltaStudy](../KNDeltaStudy.lean) records all predictions and observations in
[KNDelta](Data/KNDelta.csv). Preserve at least 48 bits through the arithmetic. Reproduce with `lake exe KNDeltaStudy | cmp - Research/Data/KNDelta.csv`.

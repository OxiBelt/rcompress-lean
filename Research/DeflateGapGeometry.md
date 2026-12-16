# Locate long zero runs without replaying every slot

[GapGeometry](../RCompress/Formats/Deflate/Coupled/GapGeometry.lean) chooses nonnegative counts a, b and c of long runs before
the literal, between the marks, and after the end marker. They
sum to L. A long run cannot cross a live mark. With i < j and
N total widths, the exact necessary inequality is

    (i − 138a)₊ + (j − i − 1 − 138b)₊
      + (N − j − 1 − 138c)₊ + 2 ≤ Q.

The subscript denotes truncation at zero. The induction accounts
for the case where a single repeat covers both live marks.
With L = 2, Q ≤ 25 and j = 256 there is no room to put a long
command after j. One long command and 25 other slots would
reach only 163 positions.

[KCGapsStudy](../KCGapsStudy.lean) enumerates the allocation triples for one through three
long commands, Q from 2 to 25 and four different suffix lengths.
[KCGaps](Data/KCGaps.csv) counts positions and allocations separately. Reproduce with `lake exe KCGapsStudy | cmp - Research/Data/KCGaps.csv`.

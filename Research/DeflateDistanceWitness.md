# Fill every learned price slot in a complete tree

## Extremal complete tree

Use the following distance widths, in increasing
symbol order beginning at zero.

    1 2 3 5 5 6 6 7 7 8 8 9 9 10 10
    11 11 12 12 13 13 14 14 15 15 0 15 0 15

The omitted final symbol also has zero width. Combine
these distances with the existing dense literal/length
book. The Kraft budget is full. [DistanceWitness](../RCompress/Formats/Deflate/Learned/DistanceWitness.lean) proves the
counts, legality under the complete-tree rule and
exact header relation. The transmitted charge list
skips four and advances by one at every subsequent
active index. This attains [the bound](DeflateDistanceMaximum.md).

[JTreeStudy](../JTreeStudy.lean) re-reads the header with a nonempty bit
suffix and compares both alphabets. Reproduce [JTree](Data/JTree.csv)
with `lake exe JTreeStudy | cmp - Research/Data/JTree.csv`. The blank charge columns mark omitted
symbols. The construction tests price diversity and
does not aim to minimize header cost or payload size
on an ordinary source.

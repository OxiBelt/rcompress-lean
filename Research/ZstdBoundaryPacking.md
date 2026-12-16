# One triple recovers both repeat cases

## Recover the second case

A [boundary](ZstdBoundaryPair.md) obtained by extending a
suffix has more structure than an arbitrary pair. A literal
or explicit offset has identical status fields. For value
one swap the positive constraint's first two coordinates.
For two swap its final two. For three read the positive
third coordinate as the requested distance d. The fresh
case needs d positive and its predecessor first slot d+1
admitted by the positive first constraint. On success it
has the form (d+1, second, *).

[BoundaryPacking](../RCompress/Formats/Zstd/Reverse/BoundaryPacking.lean) proves all cases by substitution and the stronger
nonemptiness result. An empty positive record forces the
fresh record to be empty as well. Thus one triple and a
two-bit relation tag describe a live boundary, plus a
separate impossible state. A positive-only case can be
used after a prepended literal.

## Counter grid

[YShapeStudy](../YShapeStudy.lean) checks 13,020 placements over a literal and five
copy distances, including invalid tags. The factored
representation reconstructs both complete records. At
distance one the 288 live cases include 48 failures in
the fresh case. Two extra factored encodings decode to
already represented pairs. Reproduce [YShape](Data/YShape.csv) with `lake exe YShapeStudy | cmp - Research/Data/YShape.csv`.

A structural comparison of unnormalized tags would miss
some opportunities to join identical states. Retain the
semantic coverage test until canonicalization is proved.

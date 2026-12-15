# Distinguishing extents through the final pointer

The [fixed-extent proof](ContainerTileSeparation.md)
leaves the length externally known. When different
lengths share a checkpoint, a few extra trailing
padding chunks appear invisible. Their presence
changes no resource header and no earlier resource
address. The closing directory, however, occurs
later.

[TileExtent](../RCompress/Formats/Container/TileExtent.lean) gives a general splice theorem for sources
ready for a trailing directory. Start with the frame
prefix for P and append the directory and footer for
Q. The output still parses as chunks, regardless
of whether the cursor positions agree. Plain sources
have no earlier directory or footer. The unique
advertised directory therefore begins at the cursor
of P. The footer supplied by Q contains the cursor
of Q, even when its file-size field is unspecified.
Successful closure forces those two values to agree.

## Consequence for saving a checkpoint

For a tile history the cursor equals nine plus the
variable extent. Consequently a successful splice
forces equality of extents. Applying the previous
visibility and offset argument, `universal_tail`
proves that zero-credit acceptance holds exactly
for identical histories, assuming each fits its
serialization bounds. This applies under either
footer convention and either trailing padding policy.

A future reader with no separate byte count cannot
identify states solely by their copied row sequence.
The counterexample needs no payload bytes. The
argument relies on exact validation of the final
pointer and a permitted trailing directory. It would
not justify the same lower bound for an interface
allowed to skip those checks.

## Evidence

[TExtentStudy](../TExtentStudy.lean) compares all histories of extents zero through
ten against one another under four profile choices.
All 45,796 splices pass basic parsing. Exactly 428
pass execution. Among the 35,640 unequal-extent pairs,
1,496 preserve the entire directory value but have
the wrong pointer. The experiment is quadratic in
the enumerated histories. Distinguishing one pair
requires constructing just one closing suffix.

Replay [TExtent](Data/TExtent.csv) with `lake exe TExtentStudy | cmp - Research/Data/TExtent.csv`.

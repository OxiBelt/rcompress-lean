# Parallel lane resolution by table doubling

## A masked substitution

A lane is a value, an external history address, or the index of
an earlier lane in the same issue. Use one immutable descriptor
table per stage. At an internal reference to lane j, fetch the
descriptor of j. Leave all other entries alone. The final gather
uses only literals and the history snapshot.

[PointerDoubling](../RCompress/Algorithms/Waves/PointerDoubling.lean) proves `twice` by arbitrary indexing. This equation even
accounts for a malformed index, which is left unresolved by the
table lookup. `logarithmic` proves the exact path length after
r synchronous stages. A loop that reads from the partially updated
new table does not implement the same depth model. A port may
double-buffer, use an immutable register source with a separate
destination, or prove an alternative schedule independently.

## Why the result is the scalar output

At a substituted lane, the source already denotes the required
byte and has its own strictly earlier dependency, if any. `doubled`
therefore preserves the [lane invariant](WaveSymbolicLanes.md).
After the stages, `materialized` returns exactly the scalar output
or refuses because there is still an internal reference. The
one-based index of an unresolved descriptor decreases by at least
one per serial substitution. The value zero denotes a resolved
lane. From this potential `full` derives the sufficient limit
2^r ≥ number of lanes. Empty issues and explicit literal seeds
are included.

## Costs and checks

The abstract dense implementation uses n lane updates at each
stage, at most n internal lookups, and one final gather. Two
descriptor arrays of n cells suffice for ping-pong substitution.
The list executable converts a table to an array and maps the
next list. The independent single-step oracle prioritizes clarity
and is not a cost-equivalent implementation.

[WJumpStudy](../WJumpStudy.lean) checks every entry against serial walking and the original
output for stages zero through eight. At width 256 the uniform
distance-one case takes 2,048 dense updates with 1,793 active
lookups. The mixed arithmetic-distance case takes 768 dense
updates with 269 active lookups. Reproduce [WJump](Data/WJump.csv) with `lake exe WJumpStudy | cmp - Research/Data/WJump.csv`.
Do not equate active lane count with instruction count. A masked
instruction can have the same cost for one active lane and many.
The known within-match periodic construction is a strong alternative
on long uniform copies and will need its own comparison.

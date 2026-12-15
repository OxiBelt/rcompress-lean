# Return every admitted position with its original index

The shared size array runs from the empty suffix toward the
full suffix. The two [cursor scans](ContainerPlacementCursor.md)
run in physical file order. Reverse their paired output before
zipping with the sizes. Retain the query number, since dropping
invalid positions changes the location of a cut in the final
vector.

[PlacementVector](../RCompress/Formats/Container/PlacementVector.lean)
implements this composition. `candidates` always gives n+1
optional entries. `live` removes failures. For a writable
source with no prior directory or footer, `measured_at`
identifies each slot with the single-cut procedure that
reconstructs an entire candidate. `present` proves the
resulting list contains exactly the successful observations.
The caller can recover a physical split from query i by
taking n−i original pieces on the left.

## Structure useful for selection

Consider the output in increasing query order. The next
position is physically earlier. Left header weight never
increases, and right weight never decreases. Each observed
queue is the maximum of those two weights. Furthermore the
difference between index availability and complete byte
length respects the [position inequality](ContainerPlacementCosts.md).
The theorem `ordered` proves these conditions on every
ordered pair even after filtering. Equality is possible in
both side weights when a cut only crosses padding.

Store O(n) scores, compute two metadata scans, a single
size vector and n+1 local tests. The full operational charge
must include constructing the original directory, header
bytes, the order traversal and any arithmetic on large
naturals. This step does not select a particular objective
or construct n+1 physical files. It admits structurally
valid positions. Additional semantic restrictions on
resource references are still required in an archive
application.

## Oracle

[OVectorStudy](../OVectorStudy.lean) rebuilds each cut
independently on 25 inputs and requires equality of all
scores, identifiers and list order. It also checks uniqueness
of indices, both side weights, queue coherence and pair
order. All 783 admitted entries and 49,529 pair checks
passed. The pair loop is diagnostic quadratic work excluded
from the candidate generator. Replay [the table](Data/OVector.csv)
with `lake exe OVectorStudy | cmp - Research/Data/OVector.csv`.

# Check insertion adjacency locally

Inserting a directory emits the event **other** and the final
footer emits another **other** at EOF. Padding contributes no
event. Rebuilding and scanning the entire changed sequence for
every position is unnecessary.

[OrderGaps](../RCompress/Formats/Container/OrderGaps.lean)
proves that the positive-resource ordering predicate accepts
the changed event stream exactly when all the following conditions hold.

1. The original event stream is valid and has a resource start.
2. The last nonpadding event before the insertion is not a
   resource metadata header.
3. The first nonpadding event following the insertion is not
   resource footer metadata.

For the executable position guard the absolute directory
pointer must also fit the nine-group limit. Missing neighbors
are treated as neutral. This check addresses structure. A
position can still split a live compressed channel or affect
an absolute reference.

## Derivation

Appending an **other** at EOF repeats the same neutral
adjacency test used by the original endpoint predicate. A
directory at the cut does not change the data subsequence or
the resource count. For the adjacency component, passing through
the inserted neutral event requires exactly the two boundary
conditions above. Deleting it creates an adjacency that is
already legal under those conditions. The proof inducts over
the left events, preserving the preceding event as a parameter.
Consequently if the original sequence fails the global test,
no gap can salvage it under this insertion scheme.

In a batch encoder, scan the original events once. Compute
the carried left event in forward order and the next event
in reverse order. Update neither on padding. After initialization
the predicate uses two comparisons per index, in addition to
the pointer bound. These observations do not include forming
the two arrays or evaluating numerical feasibility.

## Negative result and replay

[OGapStudy](../OGapStudy.lean) enumerates all words through
length six over the seven events and an additional padding
case. For each of 2,054,353 gaps, it compares a complete
ordering scan after insertion to the shared predicate. There
were 37,377 accepted cuts and 5,698 adjacency failures after a
successful base test. Testing only the physically adjacent
chunks introduced 992 mistakes. For example, a metadata header
separated from a resource by padding still constrains the gap
immediately after that padding.

Replay [the table](Data/OGap.csv) with
`lake exe OGapStudy | cmp - Research/Data/OGap.csv`.

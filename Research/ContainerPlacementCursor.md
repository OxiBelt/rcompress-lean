# Two traversals for all insertion-site metadata

The [position formula](ContainerPlacementCosts.md),
[adjacency guard](ContainerOrderGaps.md) and
[range tests](ContainerPlacementLimits.md) require small
summaries of each side. Reconstructing those sides by slicing
and traversing the original list at every cut would cost n(n+1)
chunk visits for n chunks.

## State and layout

[PlacementCursor](../RCompress/Formats/Container/PlacementCursor.lean)
defines the independent summaries and their incremental
implementations. Start the forward pass at byte five with
zero observed header weight and a neutral neighbor. At each
chunk, advance by its exact wire size. Add its directory header
weight if it has a content row, and retain the last nonpadding
event. Start the reverse pass with zero remaining weight,
a neutral neighbor and no address. Add weight and retain the
nearest nonpadding event and largest remaining content address.

The two scans each include their empty boundary. Thus both
have n+1 states in physical order. Zip first and reverse once
to align them with the size solver, whose query zero follows
all original chunks. The theorem `lookup` identifies the
result with the two sides of every independently formed split.
`progress` recovers the exact insertion position.

A copied header consists of its original outer length field
and raw content header. The executable `scan` counts their
lengths independently and uses the located address directly.
`no_copy` proves equality to a reference that constructs a
directory entry first. This change avoids concatenating those
bytes during the two passes. The list model still has to
traverse fields for length. A port can cache the lengths on
the parser's first traversal.

## Work and replay

There are 2n chunk transitions plus n+1 paired states. The
direct split model scans both sides independently for n+1
locations. A port can retain the forward array and generate
the reverse side as each size arrives, avoiding a second
array of paired states. The space cost of the original chunk
list and of computing the size vector remains separate.

[OCursorStudy](../OCursorStudy.lean) checks all 1,299 cuts
from 27 inputs. Total visit counts by construction are
2,544 and 221,898 respectively. At 256 chunks the counts
are 512 and 65,792. The study compares every field with the
independent split, checks header-weight conservation, and
reports the local adjacency result before file-wide filtering.
Replay [the table](Data/OCursor.csv) with
`lake exe OCursorStudy | cmp - Research/Data/OCursor.csv`.
The counts charge transitions. Work inside each transition varies.

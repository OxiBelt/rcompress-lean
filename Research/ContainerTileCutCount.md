# A complete numbering of live packet cuts

The [packet transducer](ContainerTilePackets.md)
can suspend at positions unavailable to a whole-tile
checkpoint. [TileCutCount](../RCompress/Formats/Container/TileCutCount.lean) numbers its live states for a
fixed footer convention. The [aggregate offset](ContainerTileAggregate.md)
O(k) counts all histories of extent strictly below k.

| Position | Population | Maximum prefix bytes |
| --- | ---: | ---: |
| Incomplete introduction | 9 | 8 |
| Tile boundary | O(104) | 112 |
| After 03 | O(100) | 109 |
| After 03 02 | O(100) | 110 |
| After 03 02 00 | O(100) | 111 |

The resource opener can be live only after at most
99 completed tile bytes. Rejecting an impossible
resource at the opener is important for this count.
The three pending phases therefore use the smaller
population. Together the five blocks have exactly
55,709,408,628,591,633,561 elements.

## Representation

Use a disjoint sum of the intro cursor and the
two possible kinds of ranked history. Pair the
smaller history with a three-way phase number.
For a live header state, recover the consumed
length from the remaining fixed bytes. For a tile
state use the mixed rank from the live four-lane
window and add the appropriate block offset.
These conversions require no walk back over the
serialized input.

The enumeration and the machine transition are
defined separately. `image` shows that feeding the
prefix for each point produces the specified state.
`numbered` recovers its rank. `cover` starts from
an arbitrary successful byte prefix and finds its
point. Finally `represents` proves exact recovery
of the machine from the serialized code. Reachability
alone does not imply that all these states must stay
separate for a given observation.

[TCutStudy](../TCutStudy.lean) checks both ends and interior ranks of
every block, including all nine introduction cuts.
It compares the constructed machine, actual byte
execution and serial code. The executable inverse
here uses the direct mixed numbering as an oracle.

Replay [TCut](Data/TCut.csv) with `lake exe TCutStudy | cmp - Research/Data/TCut.csv`.

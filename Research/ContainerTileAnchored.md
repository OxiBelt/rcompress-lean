# An indexed inverse with reusable count windows

The [cache placement theorem](ContainerTileAnchors.md)
counts windows. [TileAnchored](../RCompress/Formats/Container/TileAnchored.lean) checks that the layout supplies
the actual [mixed inverse](ContainerTileLookup.md).

Materialize a dense array of the selected count
windows. For predicted j divide j−4 by b+f+1.
Recompute the corresponding clipped seed position a
from this slot number and fetch one four-lane value.
Advance j−a times when a is earlier. Otherwise rewind
a−j times by the inverse subtraction and right shift.
Use the resulting window for both the cumulative
boundary and the local inverse.

`fetch` proves exact count equality, including the
array bound. The fallback value for an invalid slot
is unreachable under the provider contract. `space`
counts stored windows. `time` proves the selected
directional delay is within the specified budget.
`correct` equates the cached reader with the original
inverse on every 65-bit code. For a port, keep the
array outside the per-code loop. The proof assumes
an array built for the same two directional radii.

## What the savings measure

[TAnchoredStudy](../TAnchoredStudy.lean) tests all 100 possible starting positions
for each of the 64 Pareto configurations. Each then
processes 1,658 valid probes and three invalid ones.
The table records initialization from zero separately
from query work. For equal charges the sample gives

| Count windows | Data bytes | Build steps | Reconstruction steps | Maximum |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 32 | 54 | 40,287 | 50 |
| 4 | 128 | 214 | 10,082 | 12 |
| 8 | 256 | 444 | 5,187 | 6 |
| 100 | 3,200 | 5,350 | 0 | 0 |

The uncached starting calculation took 90,071
forward steps on the same 1,654 queries. Caching
adds addressing and a window fetch. These counts
exclude the common predictor, the possible final
one-byte advance, backward rank decoding and output.
A zero in the last column does not imply free decoding.
Tariffs with a more expensive backward step have
different placements and tradeoffs.

Replay [TAnchored](Data/TAnchored.csv) with `lake exe TAnchoredStudy | cmp - Research/Data/TAnchored.csv`.

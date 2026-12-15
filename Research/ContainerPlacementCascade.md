# The directory can finish sooner after moving later

The [position inequality](ContainerPlacementCosts.md) is weaker
than monotone availability. Four concrete frames demonstrate
why a selector must not simply discard later cuts when it
optimizes the number of bytes needed to read the index.

## Construction

The data chunks are empty whole resources, each occupying four
encoded bytes. Include one empty metadata record and one
corresponding repeated record. Use padding to locate the latter
at original offset 16,255. The repeat field and its directory
row both cross 16,384 at a displacement of 129. In the second
example put a further row at original offset 2,097,022. It
crosses 2,097,152 at a displacement of 130.

After accounting for ordinary pointer growth, the later of
two adjacent placements has a 127-byte directory payload.
The earlier placement has one more shifted pointer. At 128
payload bytes the outer varint itself grows. This reaches the
two coincident thresholds. In the longer fixture the extra
threshold is reached too. The result is a four- or five-byte
change in total index span for a four-byte positional shift.

[PlacementCascade](../RCompress/Formats/Container/PlacementCascade.lean)
proves the least solutions of the normalized threshold problems
and checks their availability tie and reversal. The proof is
about the reduced arithmetic problems. The mapping to these
literal wire examples is tested separately by comparing all
displacements 96 through 160 with actual encoded lengths and
using the independently verified placement writer.

| Layout | Offset | Directory bytes | Available | File bytes | Peak queue |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short, earlier | 60 | 132 | 192 | 16,395 | 55 |
| Short, later | 64 | 128 | 192 | 16,391 | 59 |
| Long, earlier | 64 | 133 | 197 | 2,097,163 | 59 |
| Long, later | 68 | 128 | 196 | 2,097,158 | 63 |

[OEdgeStudy](../OEdgeStudy.lean) requires both members of each
pair to decode with zero output allowance. Each yields 18 empty
resources and the same two metadata kinds and empty field lists.
Absolute positions are expected to change. The test also splits
the frame at directory completion and resumes parsing. Replay
[the table](Data/OEdge.csv) with
`lake exe OEdgeStudy | cmp - Research/Data/OEdge.csv`.

The two choices in each pair trade live queue bytes against
file size. In the longer case the later choice wins on both
file length and availability. Restricting comparisons to the
pair does not assert that these are the only efficient cuts.
The example deliberately uses padding to isolate multiple
width thresholds. Its occurrence rate on real archives is
unknown.

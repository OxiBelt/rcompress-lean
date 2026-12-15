# Transporting multipart resources without changing their contents

## Transport at collection time

[Reference resolution](ContainerPositionTransfer.md) needs strict
address order. The collection operations have a different requirement.
[ResourceTransfer](../RCompress/Formats/Container/ResourceTransfer.lean) proves their compatibility with **every** map on natural
positions. The checks examine the logical kind, decoded data, hash
and open draft. None of these depends on the physical position.

Move an unfinished draft's start but keep its reversed byte segments.
Map the positions of raw chunks and notes. For a completed resource
map its start and end independently. The final flag and exact filtered
list of visible resources are unchanged. The theorem `collect`
commutes the transformation with a fallible fold, including
malformed sequences. `volume` and `mass` preserve the two separate
accounting quantities. The equality of repeat predicates follows
because they project note kinds and fields, not physical offsets.

## Handoff and evidence

A writer that lazily adjusts resource positions must handle a
resource crossing a placement cut. One unconditional addition to
both endpoints can create incorrect metadata even when all decoded
payload bytes agree. The representation includes hidden resources
and notes. Matching only the visible byte list is too weak to prove
the final archive mapping.

[NResourceStudy](../NResourceStudy.lean) runs all seven prefixes of a six-record example at nine
gap positions, three widths, both visibility flags and two hash
conditions. It deliberately operates on decoded records to isolate
the collection contract. A bad checksum stops the fourth record in
both representations. This test does not authorize splitting an
active decoder at an arbitrary point. Reproduce [NResource](Data/NResource.csv) with `lake exe NResourceStudy | cmp - Research/Data/NResource.csv`.

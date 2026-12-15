# How dictionary references survive relocation

## A semantic condition on moving bytes

Directory placement can change positions referred to by the
compression headers themselves. For a gap at g and inserted extent
w use the strictly increasing map that leaves positions below g
fixed and adds w to later positions. [PositionTransfer](../RCompress/Formats/Container/PositionTransfer.lean) generalizes this to any
strictly increasing map on natural numbers. Transport both endpoints
of a resource, each chunk position, the consumer position and
every internal chunk or resource reference. External hash names
remain unchanged.

The predicates for causal order and matching addresses are invariant.
A resource can begin before an insertion and end afterwards. Its two
endpoints are transformed individually. `find` proves that even the
first-match behavior of the executable lookup is preserved. `read`,
`resolve`, `assemble`, `connect_eq` and `decode` carry this through
the decoder. The results are equal as options, covering failed
reads and all policy choices. There is no assumption about a
particular key, an available external reference, or the number of
transforms. The underlying dictionary and resource
logic is described in [source resolution](ContainerSources.md).

## Representation boundary

The theorem is over parsed headers and machine state. Renaming an
internal reference can change its wire width. It does not prove
that arbitrary relabeling gives a self-consistent byte layout.
For unchanged source chunks it will be enough to prove all such
addresses are fixed by the chosen map. An encoder that rewrites
references must also serialize new headers, adjust lengths and
re-establish the offset equations.

[NMoveStudy](../NMoveStudy.lean) exercises fragment restrictions, completion timing, external
hashes, serialized input, repeated records and both prefix orders.
Among 81,920 resolution checks, 7,920 succeed. Every transported
outcome matches, while 1,876 outcomes change under the stale
pointer control. Those differences include refusals. Reproduce
[NMove](Data/NMove.csv) with `lake exe NMoveStudy | cmp - Research/Data/NMove.csv`.

The shift is one comparison and a conditional addition per address.
The equality proof preserves lookup semantics and does not promise
a faster index. Apply the map lazily where an unchanged encoding
can be certified. Preserve the external hash namespace separately.

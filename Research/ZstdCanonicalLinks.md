# Remove redundant repeat tags

## Normal forms

When an adjacent swap exchanges equal requirements,
[the two fields](ZstdBoundaryPacking.md) agree. Replace
its link by identity. The remaining nonidentity swaps
are different from one another. The predecessor result
cannot equal a swap because it drops the last condition
and tests the previous first slot. [CanonicalLinks](../RCompress/Formats/Zstd/Reverse/CanonicalLinks.lean) proves these
cases, uniqueness of the underlying partial assignment
from its models and exact canonical equality over all
incoming histories and literal counts.

For positive-case fields (4,7,3) the four links have
distinct effects. A tag independent of those three fields
therefore needs four alternatives on this abstract domain.
This bound concerns discriminating the four operations,
without asserting that every such tag is reached by an
optimizer on the same source.

## Controls

[YNormalStudy](../YNormalStudy.lean) enumerates all four relations for every triple
of free or bound fields in six finite domains. At size
16, 4,352 of 4,913 triples require all four relations,
544 have three and seventeen have two. At size one,
eight normalized states are saved. Reproduce [YNormal](Data/YNormal.csv)
with `lake exe YNormalStudy | cmp - Research/Data/YNormal.csv`.

Canonicalization only removes equality duplicates. Price
dominance and [inclusion](ZstdDemandOrder.md) can remove
more states and must also consider the other price fields.

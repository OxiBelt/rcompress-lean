# The coalesced writer retains the exact minimum

A [normalized writer](ContainerPaddingCoalesce.md)
uses only one padding chunk for each positive gap.
Does the adverse information requirement depend on
the otherwise avoidable repeated padding? [PaddingMinimum](../RCompress/Formats/Container/PaddingMinimum.lean)
checks the question directly.

## Addresses and inverse

The ordinary frame parser recovers exactly the
emitted chunks. A padding chunk of total size q
advances the location by q without adding a copied
header. Its effect on later directory addresses
therefore equals that of q one-byte padding tiles.
Every resource still contributes its four-byte
header at the same offset. `directory` proves
equality of the complete expected directory.

To recover the abstract history, expand by each
padding chunk's wire span, including its varint.
Use the item headers for the two resource values.
Re-emission and byte comparison restrict the
decoder to the intended normalized representation.
This oracle uses memory proportional to the expanded
word and is separate from direct packet processing.

## No hidden extent

An encoder in `Sufficient` receives bytes and must
reproduce the zero-credit decision on every future
suffix. Only the upper bound on extent and the
convention are supplied. Restricting such a scheme
to the new wire images would yield an encoder on
the [distinguishable tile histories](ContainerTileAggregate.md).
Conversely the actual inverse and mixed rank recover
every normalized history. The necessary and
sufficient capacity therefore remains O(n+1), where
O is the cumulative population function in the
source, not asymptotic notation. The [closed width
formula](ContainerTileAggregateWidth.md) applies
without changing the three exceptions.

[PStatesStudy](../PStatesStudy.lean) crosses all histories within several small
bounds and samples longer extents through 256 under
both conventions. Every sampled prefix ranks
uniquely within its workload. Among 48,148 pairings,
868 accept. The test also requires restoration of
the full tile word from the rank. Replay [PStates](Data/PStates.csv)
with `lake exe PStatesStudy | cmp - Research/Data/PStates.csv`.

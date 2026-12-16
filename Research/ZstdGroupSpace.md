# Thirty-seven regions inside forty bits

## Prefix volumes

Place each [local rank](ZstdGroupRank.md) immediately after
the full volumes of its predecessors. The start sequence
is nondecreasing even for a zero-volume entry. Valid
coordinates lie in their half-open region. Any two valid
placements sharing an address must share the region and
then all four local digits.

[GroupSpace](../RCompress/Formats/Zstd/Joint/GroupSpace.lean) proves these facts for the whole family and evaluates
the width-128 case in the kernel. All 37 regions use
1,096,896,573,456 values. This leaves 2,615,054,320 of the
2⁴⁰ available addresses beyond the table. The volume is
above 2³⁹. That last inequality constrains this layout,
without giving a lower bound for different coding schemes.

## Boundary ledger

[ZReserveStudy](../ZReserveStudy.lean) walks both local endpoints and checks that one
region begins exactly where the previous one ends.
[ZReserve](Data/ZReserve.csv) records each exclusive upper bound, volume and
field radix. Reproduce with `lake exe ZReserveStudy | cmp - Research/Data/ZReserve.csv`. A future ranker can
load the base for a known region and only needs the
inverse lookup when decoding. Share the table across all
rows of the same layout. Unused entries remain invalid as
proofs of a real token path.

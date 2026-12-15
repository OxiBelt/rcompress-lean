# A bit codec for bounded rank intervals

A [minimum-count partition](ContainerTileSchedule.md)
still needs a concrete representation. [TileBlockCodec](../RCompress/Formats/Container/TileBlockCodec.lean) allows
a shared rule to choose the lowest admissible extent
of each group from the already decoded later groups.
The upper extent C remains fixed.

## Rank interval

For a lower limit L the permitted mixed ranks occupy
the interval from O(L) inclusive to O(C+1) exclusive,
using the [cumulative counts](ContainerTileAggregate.md).
Subtract the lower endpoint and write the smallest
fixed width covering the remaining population.
`Range.minimum` proves that no injective field for
that set uses fewer bits. The inverse reads exactly
that many low-first bits, adds the starting offset
and checks membership through the mixed decoder.
Unused patterns cannot produce a legitimate group.

Write later groups first. On reading the known
group count, recover those groups, evaluate the
rule, and decode the preceding field. The general
equivalence states that a read succeeds precisely
for an admitted list of that length followed by
the stated unread bits. The fixed specialization
always sets L to one. With that rule the bit price
is group count times one width. Greedy cuts therefore
minimize the rank bits among the permitted partitions.

This is a checkpoint format. It does not change
the container wire. The receiver must know the cap,
the rule and the number of groups. Those parameters
and any enclosing padding are excluded from the
rank-bit count. The list oracle recursively builds
and concatenates bit strings. A port can allocate
the output size and write slots into their final
positions.

## Evidence

[TBlockStudy](../TBlockStudy.lean) combines 111 histories with 17 caps.
It produces 4,010 groups, verifies the exact tail,
rejects every one-bit truncation on the 1,870
nonempty streams and checks 85 rank boundaries.
Caps 101 and 103 each produce 119 groups on this
sample. The latter needs 65 bits per slot instead
of 64. A larger cap need not reduce storage.

Replay [TBlock](Data/TBlock.csv) with `lake exe TBlockStudy | cmp - Research/Data/TBlock.csv`.

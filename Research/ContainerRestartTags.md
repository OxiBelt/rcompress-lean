# Joint count and span tags

With a [known number of blocks](ContainerRestartLengths.md)
a run of length m has m possible bit prices. If
m itself can vary between one and D, the index must
recover both m and its price without touching the
payload. [TileBlockQueue](../RCompress/Formats/Container/TileBlockQueue.lean) assigns code

    m(m−1)/2 + r

where r is the number of later resource-leading
groups. Consecutive intervals have lengths one
through D and tile the range below D(D+1)/2.

## Why all these values matter

Every tag occurs on an actual greedy grouping,
and the two conditional widths differ at every
supported cap. Distinct tags therefore produce
different pairs of requested answers. The lower
bound `required` applies to any encoding of the
groups that permits these two queries. The upper
bound rebuilds both answers from the triangular
index. The count and price are sufficient for
prefix sums of rank lengths and decoded group
numbers. They do not in themselves validate the
underlying bits.

Use the least fixed width covering the triangular
population. `tag_eq` specifies the exact accepted
field and remainder. A depth of one needs zero
bits. An outer count is still required to know
how many such empty tags exist. The direct inverse
searches intervals downward. For repeated small
depths a precomputed boundary table would avoid
recomputing triangular values. In a port use widened
arithmetic for the intermediate product.

## Replay

[TTagStudy](../TTagStudy.lean) checks all bit strings at 22 depth limits
through 128. At D = 90, the 4,095 reachable values
fit twelve bits with one unused code. Separate
seven-bit fields would cost fourteen. At D = 128
there is no bit saving over two independent fields.
The reader rejects unused codes and incomplete
tags, and preserves a fixed suffix.

Replay [TTag](Data/TTag.csv) with `lake exe TTagStudy | cmp - Research/Data/TTag.csv`.

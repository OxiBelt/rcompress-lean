# Exact bit lengths for independent restart runs

The [reverse rank code](ContainerTileBlockTrade.md)
reduces bits by allowing a dependency on the next
block. To restart independently, a reader must be
able to locate each run of such blocks. How much
information determines a run's bit length without
decoding any of its rank payload?

## Two possible conditional widths

For a cap C ≥ 4 let W be the unrestricted nonempty
width, A the width for a full block and B the width
for extents C−3 through C. In a run of m ≥ 1
greedy blocks let r count those **after the first**
whose first tile is a resource. [TileBlockDP](../RCompress/Formats/Container/TileBlockDP.lean) proves

    length = W + (m−1) A + r (B−A)
    A+1 ≤ B ≤ W ≤ A+2.

The lower inequality follows by comparing the sum
of four consecutive populations with twice the
last one. For the upper inequality, induction on
the recurrence shows that four more bytes increase
the population by at most a factor of eight once
C ≥ 4. The cumulative formula then gives at most
four times the full-block population.

Thus restarting before padding spends one or two
rank bits. Restarting before a resource spends zero
or one. This charge excludes the directory itself.

## Tight information bound

Full blocks can begin either with a resource or
with a pad. Fill the remaining space with padding.
Every such sequence is a genuine greedy partition
because every group is full. All r between zero
and m−1 occur and yield distinct prices. A code
for recovering the length when m is already known
therefore needs at least m possible values, and r
itself attains that bound. The need is for independent
length queries. A sequential decoder can discover
the length by parsing the chain.

[TPriceStudy](../TPriceStudy.lean) varies C from four through 103. The 1,500
witnesses cover all counts at lengths one, two,
four and eight. Another 6,400 six-block shapes
exercise the ordering of the leading tiles.
B−A is two in 22 cases and one in 78. At 72 caps
the resource boundary has no rank-bit surcharge.

Replay [TPrice](Data/TPrice.csv) with `lake exe TPriceStudy | cmp - Research/Data/TPrice.csv`.

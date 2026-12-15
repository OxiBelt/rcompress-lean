# A fixed payload and two opening fees

A run start removes a conditional dependency
and incurs a [directory tag](ContainerRestartTags.md).
Where should the starts go? [TileRestartOpt](../RCompress/Formats/Container/TileRestartOpt.lean) derives a
cost that depends only on the chosen starts.
Hold the original greedy block list and its
order fixed. A cut changes neither its content
nor the cap.

For each block g assign a rate R(g) equal to the
width a predecessor would need if followed by g.
This is A when g begins with padding and B if it
begins with a resource. For a run of blocks, its
rank length is the unrestricted width W plus the
sum of the rates of every block except its first.
Rearrange the charge for all runs as

    sum of R(g) over all blocks
    + sum of (tag width + W − R(first)) over runs.

`decompose` proves equality to [actual wire
length](ContainerRestartCodec.md). All fees are
nonnegative. The penalty over tag width is at
most two bits. The validity proof checks both
parts of every split. Relaxing the final block's
conditional lower bound to one preserves validity.

## Why filling to the limit can lose

Take cap four and depth two. Make three full
blocks beginning with a pad, a resource and a
pad, respectively. The grouping of two blocks
then one costs 13 bits. Cutting after the first
instead costs 12 because the resource begins
the second run. The kernel checks both encodings
and their legality. The minimum-count law for
the original blocks does not settle this different
placement decision.

[TFeeStudy](../TFeeStudy.lean) tries all binary leading-tile patterns
through seven blocks for three caps and four
depths. It prices 64,668 allowed partitions by
actual bit emission and checks the formula.
Regular longest-run cuts lose in 680 of 3,048
cases, by up to six bits. The enumeration is
exponential and serves as an oracle for more
efficient schedulers.

Replay [TFee](Data/TFee.csv) with `lake exe TFeeStudy | cmp - Research/Data/TFee.csv`.

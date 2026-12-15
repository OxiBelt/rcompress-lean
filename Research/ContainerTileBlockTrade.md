# Use the next tile to shorten the preceding rank

The [fixed-width code](ContainerTileBlockCodec.md)
pays for every extent from one to C in every slot.
With longest-fitting cuts, if the next group starts
with a one-byte tile then the preceding group is
full. If it starts with a four-byte tile then the
preceding extent is in [C−3,C]. These are the only
two cases.

[TileBlockTrade](../RCompress/Formats/Container/TileBlockTrade.lean) writes the final group at the ordinary width.
As the reader moves backward it already knows the
first tile of the next group. Apply the corresponding
interval width to the current field. There are no
extra transition markers. `criterion` proves that
the width restrictions are both necessary and
sufficient for the grouping to equal greedy packing
of the concatenated word. `compact_iff` gives the
exact bit language and tail law. The group count
and cap remain external.

The new code uses no more rank bits than **any**
legal fixed-width partition at the same cap.
This proof does not compare different caps or
different external information. Decoding the earlier
fields now depends on later groups. A fixed-width
reader can address slots independently.

## Workload study

[TTradeStudy](../TTradeStudy.lean) records six workloads at each cap from
4 through 103. The frontiers minimize rank bits,
number of groups, maximum actual extent and rank
dependency depth. The last coordinate charges one
round for independent fields and one per group for
the serial reverse path. It excludes local unranking,
output assembly and reading the external parameters.

There are 483 strict bit savings among the 600
matched pairs. Of the 1,200 candidate rows,
340 survive, including 159 reverse rows. On the
521-byte all-padding input the best fixed size is
330 bits. A reverse code at cap six uses 263 bits,
but needs 87 dependent rank decisions. At that
same cap the fixed code costs 435 bits. On the
all-visible case the best sizes differ by only
five bits, 336 versus 331. Keep the direct option
available for latency and random access.

Replay [TTrade](Data/TTrade.csv) with `lake exe TTradeStudy | cmp - Research/Data/TTrade.csv`.

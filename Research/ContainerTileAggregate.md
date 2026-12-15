# The exact cost of an unknown extent

Suppose a reader knows only an upper limit n on
the variable extent. Saving a fixed-size extent and
a maximum-width rank wastes codes because smaller
extents have fewer histories. [TileAggregate](../RCompress/Formats/Container/TileAggregate.lean) orders histories
by extent and then by their reversed online rank.

If O(j) is the starting index for extent j then
O(0)=0 and O(j+1)=O(j)+A(j). By the four-step
recurrence this sum telescopes to

    2 O(j)+1 = A(j+3).

In particular the number of histories through n
is (A(n+4)−1)/2. Encode a word of span j by adding
O(j) to its saved index. The inverse locates the
unique interval and subtracts its left endpoint.
The proof establishes both inverse laws, exact
out-of-range rejection and a dense numbering.

## Information and implementation

[Different pointers](ContainerTileExtent.md) and
[distinct directories](ContainerTileSeparation.md)
distinguish every unequal pair by a valid appendix.
For the family satisfying the serialization bounds,
`minimum` gives necessity even when the restored
reader only reports whether the suffix is accepted.
Decoding a rank and rerunning the original decision
procedure gives sufficiency. This treats the upper
limit as external and allows arbitrary future suffixes.

The simple inverse searches downward and may recompute
earlier counts. It is an oracle. A small table of
monotone offsets or an inverted rolling window would
avoid repeated summation. Plainly adding an extent
field remains viable when saving arithmetic is more
important than the number of retained bits.

## Exact thresholds

The kernel proves the 64-bit maximum extent is 101.
Supporting every extent through 103 needs 65 bits
in total, down from 71 with separate fixed fields.
The two corresponding populations are
15,296,773,213,570,353,444 and
36,451,839,895,095,363,876. No payload bytes are
counted. These are cardinalities of checkpoint
languages.

[TAggregateStudy](../TAggregateStudy.lean) compares the offset formula, small exhaustive
lists and 8,792 inverse probes through extent 256.
Replay [TAggregate](Data/TAggregate.csv) with `lake exe TAggregateStudy | cmp - Research/Data/TAggregate.csv`.

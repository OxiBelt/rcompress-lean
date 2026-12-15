# Invert the lagged count window

A decoder for the [bounded ranker](ContainerTileRegister.md)
could store a table of all 104 counts. The inverse
recurrence instead reuses its four working lanes.

[TileUnpack](../RCompress/Formats/Container/TileUnpack.lean) seeds the window in n forward steps. For a window
ending at size k ≥ 4, the preceding oldest count equals

    A(k−4) = (A(k) − A(k−1)) / 2.

The larger lane is at least the smaller one and their
difference is even. Thus unsigned subtraction followed
by a one-bit right shift recovers the exact value.
For the first three bytes the window is unchanged.

## Loading and validity

Reject n above 103 before seeding. Compare the supplied
index against the last lane and reject the unused
interval. Select the one-byte interval using the
penultimate lane. For either remaining interval subtract
its start using the recovered count. Each subtraction
has an explicit no-underflow proof. Prepend the recovered
tile and retreat by its byte length. Extents below four
leave only padding.

`read_eq` equates the accumulator walk with the
independent natural-number unranker in reverse order.
`rejected` characterizes failure exactly. `roundtrip`
and `canonical` establish both directions between
successful saves and successful loads. The decoder
cannot accept a second rank for the same history.
These laws concern tile words. A wire reader still
needs to recognize exactly the admitted bytes.

A future port can reuse a small forward window and
execute at most n backward count updates, with no
size-indexed table. The reference decoder constructs
a list of output tiles and the counter n is a natural
number checked on entry. Neither output nor the extent
is included in the five 64-bit working values.

## Evidence

[TReadStudy](../TReadStudy.lean) probes all indices through extent 21, the
three interval boundaries, and samples through extent
111. Among 16,476 comparisons, 15,778 succeeded,
420 failed the rank check and 278 failed the extent
check. Every success was re-encoded exactly.

Replay [TRead](Data/TRead.csv) with `lake exe TReadStudy | cmp - Research/Data/TRead.csv`.

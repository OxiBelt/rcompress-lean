# Appendable checkpoints at the counting bound

The [minimal code](ContainerTileMinimum.md) has a
direct unranking algorithm. Naively appending a tile
changes the interval boundaries for all older symbols.
Instead number the history **in reverse order**. Each
append now prepends one tile to the ranked sequence.

## Streaming invariant

[TileRank](../RCompress/Formats/Container/TileRank.lean) keeps the current extent n, the rank r and the
window A(n) through A(n+3). Padding advances one byte
without changing r. For a resource with hidden bit h,
add A(n+3) + h A(n) to r and advance four bytes. The
`reverse` theorem establishes the invariant at every
cut. `resume` shows that rebuilding the window from n
and processing the rest gives the identical final state.
Thus at a known extent the stored checkpoint needs only
the rank. Include the extent separately when it is
not externally available.

For decoding, a forward pass rebuilds the four counts.
The inverse update recovers the oldest count by halving
the difference of the two newest counts. Choose the
appropriate rank interval and prepend the recovered
tile to an output accumulator. The proof equates this
walk with the independent direct decoder followed by
reversal. `direct` proves the inverse and `rejects`
characterizes all out-of-range indices.

This uses one to four count advances per tile on input,
then n forward steps and at most n backward steps for
loading. Four counters plus the index require arbitrary
precision. The linear bound is in arithmetic operations.
It does not imply linear bit work or constant bytes of
temporary storage. A future implementation can trade
count recomputation for larger live checkpoints.

## Replay

[TRankStudy](../TRankStudy.lean) covers 1,269 histories with 8,165 interruption
points. It probes the first invalid index at each size
and checks the direct ranker for extents below 129.
At 4,096 tile bytes the rank space needs 2,565 bits.
Already at 101 bytes the leading rank fits 64 bits
while the lookahead counters do not.

Replay [TRank](Data/TRank.csv) with `lake exe TRankStudy | cmp - Research/Data/TRank.csv`.

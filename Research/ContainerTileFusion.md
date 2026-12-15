# Fusing canonical scans and rank updates

[TileFusion](../RCompress/Formats/Container/TileFusion.lean) instantiates the [direct scan](ContainerTileScanner.md)
with [bounded rank updates](ContainerTileRegister.md).
Reject a total length above 112. Check the fixed nine
bytes and advance the register on each variable tile.
Save the extent and rank, dropping the working window.
Recover with the [reverse register](ContainerTileUnpack.md).
Reject large natural-number indices **before** converting
them to a 64-bit value. Otherwise an out-of-range
index could alias a valid checkpoint.

## Exact scope

`writer` equates this path to the frame-based
reference on every input within the total byte bound.
`reader` proves the corresponding extent restriction
on all keys. `restore` and `canonical` prove both
inverse laws. `continuation` applies to every suffix,
including invalid archive endings. A missing compact
result means this representation cannot be used. It
does not itself justify rejecting general input.

The consuming scan needs one update per tile and at
most 103 successful byte advances after the introduction.
It avoids allocating chunk records or an intermediate
tile list. The rank and four count lanes are live
during the scan. The returned index needs one word
plus an external extent or separately recorded length.
The Lean list implementation computes input length.
The restoring reader still materializes a word and
its bytes. Its use is appropriate where saving a
checkpoint is much more common than restoring one.

## Experimental checks

[TFuseStudy](../TFuseStudy.lean) compares both writer paths over both footer
conventions, including probes at extents 100 through
105. Of 1,258 canonical prefixes, 1,060 fit. Each
input position is then XORed with one. Among 87,020
edits, 9,078 form other valid compact histories,
illustrating why arbitrary changes must not all be
classified as corruption. The reader also compares
378 indices, including the first unused value and
values above the register width. Ninety-six succeed.

Replay [TFuse](Data/TFuse.csv) with `lake exe TFuseStudy | cmp - Research/Data/TFuse.csv`.

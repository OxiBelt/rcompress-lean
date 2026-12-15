# Checkpointing canonical byte prefixes

An exact count is useful only when the reader can
identify the domain that supports it. [TileCodec](../RCompress/Formats/Container/TileCodec.lean) takes a
fixed footer convention and a prefix consisting of
the common frame introduction followed by the
[three allowed tiles](ContainerTileFamily.md).
It parses chunks using the ordinary frame reader,
classifies their values and compares a reconstruction
with the original bytes. This last check prevents
accidental normalization of a different encoding.

## Contract

`language` equates recognition with membership in
the exact image of the existing serializer. `roundtrip`
and `canonical` invert successful encodings and
decodings in both directions. `rejects` identifies
the first unused index. `use_all` reaches every
smaller one. The decoded prefix length equals nine
plus the saved extent. `bounded` relates the index
to the [exact width](ContainerTileExact.md).
Keep the extent and convention separately.

For all suffix bytes, `preservation` equates the
zero-credit decision after restoration with the
original execution. On serializable tilings a
directory for a different history of equal extent
must fail. The rank saves no raw metadata outside
this family. Falling back on a recognizer miss is
essential. A different legal length spelling would
change subsequent absolute offsets.

## Costs and vectors

The reference path creates the frame, list of
tiles and canonical comparison bytes, then folds
the rank. These structures grow with the prefix.
Restoring also constructs the original bytes for
the continuation. A future pipeline could combine
recognition and rank updates while retaining this
path for independent checks.

[TCodecStudy](../TCodecStudy.lean) exercises both footer conventions and all
or sampled indices through 512 tile bytes. It checks
2,422 byte round trips and appends the nonminimal
zero-length encoding 0x80 0x00 to each. The ordinary
frame parser accepts all these extensions. The compact
codec refuses all of them. It also tests 2,376
different visibility patterns and 2,414 differing
neighbor-rank directories at matched extents.

Replay [TCodec](Data/TCodec.csv) with `lake exe TCodecStudy | cmp - Research/Data/TCodec.csv`.

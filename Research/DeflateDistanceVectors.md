# Cross-check the complete learned tree in both wrappers

## Handoff vector

[DistanceVectors](../RCompress/Formats/Deflate/Learned/DistanceVectors.lean) extends the [supplied-header writer](DeflateLearnedBlock.md)
to gzip and zlib. Gzip adds its validated header and
eight trailer bytes. Zlib adds six bytes without a preset
or ten with a preset identifier. The source history
must match the dictionary supplied to the decoder.

[JWrapStudy](../JWrapStudy.lean) wraps the [27-price witness](DeflateDistanceHistory.md).
The transmitted gzip header has extra data, name,
comment and header checksum. The plain zlib wrapper
uses level two. Both recover 16,594 zero bytes.
The hex for the underlying DEFLATE block is in [JWrap](Data/JWrap.csv).

```sh
set -eu
lake exe JWrapStudy .lake/learned-distance | cmp - Research/Data/JWrap.csv
base=.lake/learned-distance/peak
gzip -dc < "$base.gz" | cmp - "$base.bin"
pigz -dc < "$base.zz" | cmp - "$base.bin"
lake exe Pipe deflate 1 2 16594 < "$base.raw" | cmp - "$base.bin"
lake exe Pipe gzip 5 16594 < "$base.gz" | cmp - "$base.bin"
lake exe Pipe zlib 2 16594 < "$base.zz" | cmp - "$base.bin"
```

All five checks passed locally. Only Lean generates
the compressed output. The independent decoder runs
supply vector evidence without measuring throughput.

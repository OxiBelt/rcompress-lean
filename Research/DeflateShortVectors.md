# Replay 47 boundary blocks in three formats

[TinyWires](../RCompress/Formats/Deflate/Coupled/TinyWires.lean) assembles 24 unit-pair witnesses, seven width-three cases,
15 width-four cases and the two-unit-leaf counterexample at
253. Several entries deliberately encode the same value with
different headers. [KCWiresStudy](../KCWiresStudy.lean) exports the source, raw block, member
and zlib stream. [KCWires](Data/KCWires.csv) includes the raw octets in hexadecimal.

The workflow checks the packet reader with one byte of output
credit. Local GNU gzip and pigz runs check cross-decoding only.
These tests provide no performance measurements.

Build the package first. Use a dedicated directory for the binary vectors.

```sh
lake exe KCWiresStudy .lake/coupled-literals | cmp - Research/Data/KCWires.csv
for f in .lake/coupled-literals/*.zz
do
  stem=${f%.zz}
  gzip -dc < "$stem.gz" | cmp - "$stem.bin"
  pigz -dc < "$f" | cmp - "$stem.bin"
done
```

# Export 256 byte optima with exact wrapper costs

[ByteVectors](../RCompress/Formats/Deflate/Coupled/ByteVectors.lean) proves decoder acceptance and the exact length additions
for the [byte-optimal selector](DeflateByteOptimum.md).
The ordinary zlib example adds six bytes. Gzip adds a variable
header plus eight bytes of trailer. The comparison keeps these
metadata choices fixed.

[KCAllStudy](../KCAllStudy.lean) writes one set of files per possible byte. The table
[KCAll](Data/KCAll.csv) includes hexadecimal DEFLATE and the lengths observed in
the encoders. The workflow additionally replays the Lean packet
readers with a one-byte output budget. GNU gzip and pigz are
used solely for independent decoding.

Build the package first. Use a dedicated directory for the binary vectors.

```sh
lake exe KCAllStudy .lake/coupled-256 | cmp - Research/Data/KCAll.csv
for f in .lake/coupled-256/*.zz
do
  stem=${f%.zz}
  gzip -dc < "$stem.gz" | cmp - "$stem.bin"
  pigz -dc < "$f" | cmp - "$stem.bin"
done
```

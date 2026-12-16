# Replay all origins and all zlib flag combinations

[NibbleVectors](../RCompress/Formats/Deflate/Coupled/NibbleVectors.lean) connects the canonical pair writer to its byte grammar.
Each spelling lifts to arbitrary window and history, so a
zlib writer may use any valid CMF and FLG satisfying the
preset condition. This theorem assumes the correct DICTID
and output check values are written. See
[RFC 1950 §2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2)
and the [gzip member format](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3).

[KNWireStudy](../KNWireStudy.lean) exports w0 through w241 for all origins plus h0
through h65 for the legal zlib settings. Each preset file
includes the full 512-byte dictionary as a separate fixture.
[KNWire](Data/KNWire.csv) records the raw hexadecimal stream and header fields.
The workflow also drives the Lean packet reader with 40 bytes
of credit. Local external decoding excludes the preset zlib
files. It includes every gzip member. No reference timings
are used.

Build the package first. Use a dedicated directory for the binary vectors.

```sh
lake exe KNWireStudy .lake/nibble-wire | cmp - Research/Data/KNWire.csv
for f in .lake/nibble-wire/*.zz
do
  stem=${f%.zz}
  gzip -dc < "$stem.gz" | cmp - "$stem.bin"
  if test -f "$stem.dict"
  then
    .lake/build/bin/Pipe zlib 3 40 "$stem.dict" < "$f" | cmp - "$stem.bin"
  else
    pigz -dc < "$f" | cmp - "$stem.bin"
  fi
done
```

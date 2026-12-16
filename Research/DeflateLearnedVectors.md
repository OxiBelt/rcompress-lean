# Replay sharp equal-byte examples through wrappers

[LearnedVectors](../RCompress/Formats/Deflate/Learned/LearnedVectors.lean) applies the spelling, preset and member theorems to the
entire [placement family](DeflateLearnedRunMinimum.md), including its interior
points. Each preset identifier represents the
original dictionary under
[RFC 1950 §2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2).
The gzip experiment uses extra data, name, comment and header
CRC. Its 25-byte header gives 62-byte run members.

[JLongVectorStudy](../JLongVectorStudy.lean) generates all eight copy counts at widths four and 71
for both seed choices. It adds the two spellings from each of
the four-byte, preset and seven-bit microexamples. The table
[JLongVector](Data/JLongVector.csv) gives the raw DEFLATE octets in hexadecimal. Supply a
dedicated directory to keep the binary vectors alongside it.

```sh
lake exe JLongVectorStudy .lake/learned-rounding | cmp - Research/Data/JLongVector.csv
for f in .lake/learned-rounding/*.zz
do
  stem=${f%.zz}
  if test -f "$stem.dict"
  then
    .lake/build/bin/Pipe zlib 3 128 "$stem.dict" < "$f" | cmp - "$stem.bin"
  else
    gzip -dc < "$stem.gz" | cmp - "$stem.bin"
    pigz -dc < "$f" | cmp - "$stem.bin"
  fi
done
```

Build the package before running the commands. The local external
checks use GNU gzip and pigz solely as reference decoders. Preset
vectors are checked with Lean. The workflow also exercises the
Lean packet readers on the unseeded forms. No timing data are
collected. Output sizes include the member or stream headers
shown here, excluding any enclosing transport.

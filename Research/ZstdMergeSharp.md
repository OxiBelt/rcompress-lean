# Attain the nine-bit saving on a legal parse

## A prefix that consumes the state reserve

In both parses emit two literal zeroes, copy three
bytes at distance one, emit a literal zero, copy five
at distance one, then emit one more zero. Compare
adjacent distance-one copies of 34 and 33 with a single
copy of 67. Both finish with another literal zero, a
four-byte distance-one copy and a literal one.

[MergeSharp](../RCompress/Formats/Zstd/Reverse/MergeSharp.lean) proves expansion and the exact nine-bit reduction
in the predicted entropy cost. It also certifies both
minimum payload sizes. The original has an optimistic
59 bits and the selected realization has 61. The merged
parse realizes all 50 predicted bits. The byte saving
is exactly one. These are fixed-parse observations.
This run-heavy input admits many other parses.

## Evidence

[USharpStudy](../USharpStudy.lean) checks every alternative and sends each winning
payload through the fixed frame envelope. The frame
sizes are 28 and 27 bytes. Direct issues fall from 24
to 23 at width four and 14 to 13 at width eight.
Reproduce [USharp](Data/USharp.csv) and the separate Zstandard 1.5.7 check
with the following commands.

```sh
set -eu
lake exe USharpStudy .lake/zstd-combine | cmp - Research/Data/USharp.csv
for f in .lake/zstd-combine/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

The sharpness claim applies to predicted bits and to
the one-byte guarantee. The realized difference here
is eleven bits.

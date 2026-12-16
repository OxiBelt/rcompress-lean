# Realize two bytes of slack per request cycle

## A legal block family

For each distance in the [four-pair cycle](ZstdAnchorRegret.md)
write sixteen literal zeroes and two copies of eight
zeroes. A cycle covers 128 output bytes. Concatenate
the cycles and append a one so that the stored literal
section contains two distinct symbols. [AnchorRelaxation](../RCompress/Formats/Zstd/Reverse/AnchorRelaxation.lean) proves
expansion and the exact requests for this fixed parse.

The [price-shift equation](ZstdAnchorWeights.md)
transfers the deficit of sixteen bits per cycle through
unchanged lengths, counts and byte residue. This gives
a two-byte underestimate per cycle. The example reaches
2,046 bytes at 1,023 cycles within the output limit.
The statement does not compare the best parses of the
same input. A long run of zeroes admits many better
representations.

## Replay

[YBoundedStudy](../YBoundedStudy.lean) constructs frames from the forced explicit
choices and checks both window rules. At 32 cycles the
predicted payload is 2,599 bytes and the actual payload
is 2,663. Reproduce [YBounded](Data/YBounded.csv) and the separate Zstandard
1.5.7 cross-check with the following commands.

```sh
set -eu
lake exe YBoundedStudy .lake/offset-deficit | cmp - Research/Data/YBounded.csv
for f in .lake/offset-deficit/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

A future filter may discard a candidate already beaten
at its lower bound. It cannot assume the bound comes
within a constant byte or two of a legal fixed-parse
encoding.

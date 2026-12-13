# Packed FSE frequency descriptions

The earlier count reader unpacked the whole byte suffix and
repacked the following sections at the end. This matters when
reading several consecutive descriptions or a table near the
beginning of a dictionary. The new `Seq.Column.transmitted`
takes the original byte list, reads the description and returns
an original suffix directly. All three normalized sequence
columns, including dictionary imports, use the packed path.
The [compact builder](LiveTables.md) handles the active slots.
The optional small alphabet bounds still apply at acceptance.
Huffman weight descriptions have a separate limited reader.

## Bit cursor and proof

`Wire.FieldCursor` maintains a valid reservoir of at most seven
unconsumed bits between requests. Use the [minimal refill](Bits.md)
for the requested width, returning the unused bytes without
a length traversal. `read_eq` proves the value and exact bit
suffix against `readLow`. `tight` accounts for bit conservation
and at most width + 7 register bits during refill. `trim`
proves that dropping just the unused high bits at the end of
the last byte gives the original unread byte suffix, including
when those bits are nonzero.

Names below are under `Zstd.FSE.Fields`. `bound_eq` covers
truncated binary fields. First read the short field. Request
one more bit exactly on the long branch. `progress` proves
a positive bit count for every successful frequency read while
mass is positive, including zero-frequency markers. The main
`loop` is well-founded on the mathematical length of the unread
bits. The executable has no `xs.length` fuel argument and no
list of input bits. `sound` and `complete` connect it to the
inductive count grammar with exact remaining bytes.
`parsed`, `emits`, `free`, `fixed` and `exact` cover both
finite alphabets and arbitrary finite offset labels. A proof
step uses the [description span theorem](OffsetSpan.md) to
compare with the dense baseline. The executable never computes
that bound from the supplied suffix.

`Path` records a sequence of actual read widths at most the
configured log bound, together with whole-byte skips.
`tablePath` constructs such a path for every successful
table read. With the [RFC 8878 column limits](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2.1)
the offset register requires at most 15 bits, the two length
registers at most 16. A request consumes at most one new byte
for OF or two for LL and ML. Extra-bit requests at the long
threshold are separate. These bounds concern the bit reservoir,
excluding decoded cells and the caller-owned input.

## Skipping four continuation groups

Every two-bit 11 adds three zero positions and continues.
Suppose the reservoir contains r bits, all ones, and the next
unloaded byte is FF. Remove that byte from the byte list and
add twelve to the count without changing the reservoir.
The old stream begins with r + 8 ones. The residual bits after
four groups are still r ones even if r is odd.

`optimal` proves the exact condition for advancing one byte
while leaving the reservoir unchanged and consuming eight ones.
`unchecked` is the counterexample to testing the byte alone.
With two buffered zero bits and byte FF followed by zero,
the run has already ended. Blind skipping spuriously adds
twelve. `looked` also covers a negative FF comparison. If the
buffer is all ones the current run cannot terminate there.
On success the inspected byte belongs to the consumed prefix.

`skip_eq` proves equivalence to the scalar loop on all inputs.
`saving` proves exactly three fewer iterations per successful
whole-byte skip, counting a final failure as an attempted read.
`blockRun` covers arbitrary full-byte runs. The counter
`count` is for cost analysis. The parser does not maintain
diagnostic totals.

## Workloads

```bash
set -euo pipefail
lake build CountStudy
lake exe CountStudy --oracle
lake exe CountStudy --examples | cmp - Research/Data/CountCases.csv
```

The oracle covers all 255 possible residual bit strings through
length seven, each followed by every byte and a zero terminator.
It checks the shortcut, run result and billing. Ten numerical
alphabets give 652,800 threshold comparisons. The full two-byte
population has 1,074 accepted descriptions at maximum log eight.
The fixed five-position and unrestricted readers agree on
this population by the description size bound.

[Synthetic cases](Data/CountCases.csv) change the suffix length
independently of the description length. On 131,068 bytes of
extreme frequency data there are 524,265 scalar iterations,
131,070 with batching and 131,065 whole skips. A further
4,096 supplied bytes do not change any of those counts.

[Corpus measurements](Data/Counts.csv) include the 907 normalized
tables in the [prior experiment](LiveTables.md). Each separate
call counts its own supplied suffix. The same input can thus
contribute repeatedly to the supplied-byte total. These numbers
are lengths observed at the API. The experiment does not
measure cache traffic or wall time.

| Column | Tables | Supplied bytes | Description bytes | Scalar iterations | With skips | FF skips |
|---|---:|---:|---:|---:|---:|---:|
| LL | 300 | 1,955,247 | 3,172 | 327 | 327 | 0 |
| ML | 302 | 1,960,557 | 5,599 | 1,200 | 1,176 | 8 |
| OF | 305 | 1,971,437 | 3,401 | 328 | 328 | 0 |

The packed reader leaves 5,875,069 aggregate suffix bytes in
byte form. The burst strategy separately incurs 1,831 guard
attempts to save just 24 iterations. Each row's frontier
compares zero-loop iterations and additional burst guards
within that workload. The scalar loop has no burst guards.
Ties remain. A favorable input-volume result does not establish
that checking for FF on every pair improves throughput.

Reproduce the data from the [prepared corpus](Corpus.md).

```bash
set -euo pipefail
export LC_ALL=C
{
  first=yes
  for f in *.bin
  do
    ../../.lake/build/bin/CountStudy "$f" > ../packed-one.csv
    if [ "$first" = yes ]; then head -1 ../packed-one.csv; first=no; fi
    tail -n+2 ../packed-one.csv
  done
} | cmp - ../../Research/Data/Counts.csv
```

All 55 whole-file and packetized runs and both dictionary
fixtures passed. Recomputing the earlier table frontiers
gave identical data. This implementation uses compact storage
even for the bounded lengths. The extra field costs seen on
dense tables still apply. In a port keep input and table
policies separable, credit each successful nonzero frequency
against mass, use checked arithmetic for skipped counts, and
never apply a phase-preserving shortcut without its residual
condition. Discard high padding bits only at a completed
description boundary.

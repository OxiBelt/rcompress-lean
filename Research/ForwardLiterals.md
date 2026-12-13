# Write a reversed Zstandard stream in source order

## Algorithm and proof boundaries

[RFC 8878 §4.2.2](https://www.rfc-editor.org/rfc/rfc8878#section-4.2.2)
places the first code decoded at the high end of the stream. The
[reference](../RCompress/Formats/Zstd/Huffman/Streams.lean) forms a
logical bit list, reverses it, adds one marker bit and pads to a byte.
The adaptive [price preview](LiteralTrees.md) already knows each
stream's useful bit count. Use that information twice.

1. For a length `B` initialize the suffix with the marker followed
   by `padding(B+1)` zero bits. If that forms a full byte emit it
   immediately. All eight initial phases are distinct. Only
   `B mod 8` is needed. [ReverseSink](../RCompress/Formats/Zstd/ReverseSink.lean)
   proves that a writer restricted to prepending reversed useful bits
   must begin with exactly this trailer.
2. Read literals forwards. Prepend each low-first numeral to the
   residual bits. Emit each complete high byte to the front of the
   destination. Keep the remaining low bits for the next symbol.
   [Descending](../RCompress/Core/Descending.lean) proves the invariant,
   exact number of output bytes and temporary bound of `w+7` bits for
   fields of width at most `w`.
3. Compile the longer-first numeric fields using a width histogram.
   Starting at 1, scan positive widths in increasing order and update
   the base to `2*previous - count(k)`. Take and increment the
   corresponding counter in symbol order. A width of zero is absent.
   [Numerals](../RCompress/Prefix/Numerals.lean) proves this linear
   scan agrees with the independent rank definition. The zero counter
   is isolated, so incrementing it does not affect active words.
4. [Forward](../RCompress/Formats/Zstd/Huffman/Forward.lean) proves
   exact stream equality. Widths `[1,2,3,4,5,6,7,8,9,10,11,11]`
   and input `[10,5]` reach the temporary 18-bit bound with two
   bytes emitted on the first symbol.
5. For four streams retain all four lane lengths from support testing.
   The first three byte lengths supply the jump table. The
   [ticket](../RCompress/Formats/Zstd/Huffman/LaneTicket.lean) preserves
   each rounding point. [LaneSchedule](../RCompress/Pipeline/LaneSchedule.lean)
   advances one live symbol per lane per round, proves equivalence to
   four independent cursors, and proves that `ceil(n/4)` rounds are
   optimal given at most four symbols per round. This model excludes
   setup, lookup, shifts and store bandwidth.

## Eight-bit values, eleven-bit widths

For a complete longer-first tree the canonical base `g(k)` at level
`k` satisfies `2*g(k) = g(k+1) + count(k+1)`, with zero base at
full depth. Descending induction bounds twice the base by the number
of deeper symbols. An active symbol's numeral is therefore strictly
below the number of symbols at least as deep. Every complete book of
at most 256 entries has **eight-bit numerals**, including codes eleven
bits wide. Preserve leading zeros by retaining the width separately.
A flat 256-way tree attains 255. The incomplete vector `[11]` has
numeral 2,047. [ByteNumerals](../RCompress/Prefix/ByteNumerals.lean)
proves the bound and counterexample.

Let `x` have width `w` and the pending value `y` width `r < 8`.
The direct join would be `x + (y << w)`. If `w+r < 8`, keep it.
Otherwise split before shifting. With `k = w+r-8` compute

```text
byte = (x >> k) + (y << (8-r))
left = x mod 2^k
```

The parts of the high byte do not overlap. The residual width is at
most ten but its numerical value still fits in eight bits. If at
least eight bits remain, spill a second byte. Shifts by eight or
more must clear an eight-bit lane. Masking the shift count modulo
eight would be incorrect. For `k >= 8` keep the entire numeral as
the remainder.

[SliceSink](../RCompress/Core/SliceSink.lean) proves the arithmetic.
[ByteSink](../RCompress/Core/ByteSink.lean) implements it with
`BitVec 8` values and a four-bit width. The residual drain, indices
and width arithmetic use natural numbers. [ByteLanes](../RCompress/Pipeline/ByteLanes.lean)
proves the compactness guard holds for all transmitted books and uses
a general fallback for other books. [ForwardPolicy](../RCompress/Algorithms/ForwardPolicy.lean)
defers description emission and numeral compilation until the winner
is rendered. The entire frame agrees with the original trained
literal policy for every verified parser and block width.

## Evidence and handoff

The tests check every pair of 255 possible residual carries and 1,279
byte-valued fields of width 0–11. All 326,145 transitions agreed with
the unbounded writer. This includes unrealizable combinations. Stream
tests exercise incomplete fallback, the final lane including an empty
one, all phases and frame equality.

[Per-file results](Data/Forward.csv) cover the eleven
[Canterbury inputs](Corpus.md), 128 KiB blocks and depth 16 search.
All 33 frames decoded correctly with Zstandard CLI 1.5.7. Lean compared
the selected Huffman streams with the unbounded forward writer.
The aggregate table counts only emitted Huffman sections except for
the frame-byte column.

| Parser | Frame bytes | Huffman symbols | Rounds | Width over 8 | Two stores | Largest numeral |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Identity | 1,304,250 | 2,810,784 | 702,700 | 211,455 | 51,687 | 207 |
| Greedy | 989,593 | 131,136 | 34,555 | 6,042 | 1,720 | 207 |
| Bounded path estimator | 901,826 | 198,196 | 50,756 | 8,049 | 1,472 | 167 |

One-stream sections cost one symbol round per byte. All eleven
identity runs reach the direct join's 18-bit maximum. The largest
single useful lane in that group has 154,852 logical bits. On
`kennedy.xls`, greedy gives 244,638 bytes versus 260,496 for the
estimator. The new writer cannot change the size ranking of parsers
using the same literal selection.

The Lean output is a prepended list. In a packed implementation use
the exact lane lengths to partition the destination. Decrement each
write position inside its own slice and account for up to two
adjacent writes per active lane. No full logical bit list is needed
by the forward stream encoder. This leaves table construction, lane
extraction, output storage and block buffering to price separately.
No hardware throughput measurement is implied.

```sh
lake build ForwardStudy Vectors
.lake/build/bin/ForwardStudy .research-cache/corpus/*.bin | cmp - Research/Data/Forward.csv
lake exe ForwardStudy --summary Research/Data/Forward.csv
for input in .research-cache/corpus/*.bin
do
  for mode in forward-only forward forward-dp
  do
    .lake/build/bin/Vectors zstd-code "$mode" 131072 16 < "$input" |
      zstd -qdc | cmp - "$input"
  done
done
```

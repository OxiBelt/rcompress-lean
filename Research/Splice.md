# Joining independent DEFLATE payloads

Two jobs compress consecutive inputs independently. Can
the receiver combine the results into one stream without
replaying all the output bytes, constructing new codes or
paying for alignment blocks? The independence condition is
essential. A copy that would become legal after concatenating
the streams can still make the second input invalid on its own.

This problem has prior art. Mark Adler’s
[gzip joining example](https://github.com/madler/zlib/blob/develop/examples/gzjoin.c)
discusses clearing final flags and inserting empty blocks to
restore byte boundaries. The Lean model here derives a direct
bit-level join, a phase-dependent byte law and an optimal
packing schedule under explicit assumptions. The grammar
is the [raw stream relation](Deflate.md), with both tree
policies and the stated [length-code convention](Fixed.md).
See [RFC 1951 §§3.2.3–3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.3)
for block headers, alignment and entropy coding.

## Extract once

A [piece](../RCompress/Formats/Deflate/SplicePiece.lean) stores
the exact fixed body, the exact dynamic tree description and
body, or the ignored gap bits and the stored bytes. The opening
flag can be regenerated from whether the piece is last.
Stored alignment depends on the current bit position. When
the gap shrinks keep its low-order prefix. When it grows
complete it with zeros. The length and inverse are determined by
the stored bytes. At the original position these rules preserve
even arbitrary nonzero alignment. Ignore the final stream padding
only after proving that fewer than eight bits remain.

[SpliceShape](../RCompress/Formats/Deflate/SpliceShape.lean)
proves equivalence to the stream grammar. A piece list
separates its physical source positions from the LZ tokens
it represents. Its original positions permit exact recovery of
the source bits up to the last padding. Re-encoding at *any*
position yields the same tokens. The second stream must
expand from an empty history at the joint window. The
[history requirement](HistoryCredit.md) then lets us prepend
all preceding history without changing its output, including
overlapping copies.

The executable scanner keeps absolute position and reverse
accumulators. The dynamic reader takes a
[bounded slice](../RCompress/Formats/Deflate/SpliceHeader.lean)
of at most 2297 bits, using the earlier
[sharp limit](DeflateMachine.md). The
[body scanner](../RCompress/Formats/Deflate/SpliceScan.lean)
uses measured item widths, with indexed widths and arithmetic
extra-bit bands. It can take the exact original body prefix
without computing the length of the unread input at each
block. [SpliceOne](../RCompress/Formats/Deflate/SpliceOne.lean)
and [SpliceMany](../RCompress/Formats/Deflate/SpliceMany.lean)
prove both directions of parsing. A block consumes at least
three bits. In an entropy body every token consumes at least
one bit and the terminator requires another. An initial fuel
of the input bit length suffices, even with empty blocks.
The stored reader is bounded separately by 65535 bytes.

[SpliceAdmit](../RCompress/Formats/Deflate/SpliceAdmit.lean)
checks the required history size, maximum distance and output
credit via the token summary. The LZ validity argument needs
only the length of the initial history. The result is valid
for any contents of the specified length. No checksum is
checked by a raw operation.

## Exactly when one byte disappears

Let L be the bit length of the first payload before padding.
Let R be the length of the second payload up to and including
its first stored block’s three opening bits. With no stored
block, use its whole unpadded length for R. Moving this
prefix changes the position of the next alignment. After that
point the stored data end at phase zero, and the later bytes
have the original alignment. [SplicePhase](../RCompress/Formats/Deflate/SplicePhase.lean)
proves the change in rounded end position is exactly
`ceil((L+R)/8) − ceil(R/8)`, irrespective of the later blocks.

Write a = L mod 8 and b = R mod 8.
[SpliceBytes](../RCompress/Cost/SpliceBytes.lean)
proves the total raw size after joining equals the sum of
the two input byte lengths, less **one byte precisely when
a and b are positive and a+b ≤ 8**. Every other pair
ties. Using the end phase of the entire right operand
in place of b is wrong when alignment intervenes.
The last stored-only fixture has a = 2 and b = 3
but a byte-aligned right end. It saves one byte.

[Splice.join](../RCompress/Formats/Deflate/SpliceJoin.lean)
takes a tree rule, window, initial history length, cumulative
output cap and two exact byte fields. It verifies both
operands separately, charges the left output against the
budget before accepting the second and repacks the pieces
together. The theorems `sound`, `combine` and `possible`
connect accepted pairs, admission and exact concatenation of
outputs. The byte bound includes the case of raw streams
with several stored blocks. No filler block is required.
No optimality over modified tokenizations is claimed.

## Packing with and without boundaries

The writer can emit complete bytes between unsplit field
insertions. At phase q in 0…7, any indivisible insertion of
width d into a 64-bit reservoir must satisfy q+d ≤ 64. There
is no charge here for gathering the bits of that field.
[DrainOptimal](../RCompress/Cost/DrainOptimal.lean)
defines an independent schedule relation. For n > 0 bits,
the exact minimum insertion count is `ceil((q+n)/64)`.
For n = 0 the price is zero, even with a nonzero incoming
phase. The constructive [bulk writer](../RCompress/Pipeline/DrainBulk.lean)
takes up to 64−q bits first and 64 thereafter. The proof
includes the bit sequence, the actual counter and the
64-bit pending bound. A stride that must fit every
phase independently has maximum 57. For 64×57×k bits
from phase zero this gives 64k insertions against 57k.

[SpliceWrite](../RCompress/Formats/Deflate/SpliceWrite.lean)
uses the optimal writer separately on each block. Summing
these minima can be expensive. With M positive-length
blocks the excess lies in 0…M−1, proved in
[SpliceBarrier](../RCompress/Cost/SpliceBarrier.lean).
Start with a ten-bit empty fixed block. Each later block
encodes six 255 literals with fixed codes, exactly 64 bits.
Phase two forces two calls per later block if cross-block
fields are disallowed. This valid stream attains the
upper bound for every M ≥ 1.

[CarryWord](../RCompress/Pipeline/CarryWord.lean) and
[CarryPrice](../RCompress/Pipeline/CarryPrice.lean) retain
at most 63 unfinished bits across boundaries and insert
whole 64-bit fields, with a single optional shorter
final field. [SplicePack](../RCompress/Formats/Deflate/SplicePack.lean)
proves the same output and minimum whole-stream call count.
Carrying the bits has its own cost. This metric counts
insertions after field preparation and omits source visits,
copying the partial prefix, mask and shift operations,
drains, output writes, allocations and cache traffic.
A port can choose smaller strides for simpler loads.
No hardware speedup follows from the comparison.

## Evidence and reproduction

The small test independently fills all next-width DP entries
for lengths 0…256 and phases 0…7, matching all 2056 actual
bulk schedules. It also checks 288 pairs against reference
serialization and inflation. All 64 phase pairs were tested
with and without a stored block, and with opposite ignored
tail-bit choices. Of these 256 joins, 112 saved a byte.
The remaining cases exercise both maximum dynamic headers.
The test rejects trailing bytes, truncations, insufficient
budgets, missing history and a right-hand match which could
otherwise escape across the input boundary.

In the [synthetic set](Data/SpliceTests.csv) the 4098-block
example drops from 8195 insertions to 4098. In the
[corpus](Data/SpliceCorpus.csv) the difference is small.
Join each level-six payload to the next in bytewise
filename order, wrapping after the last. This includes each
input twice. The 5621568 output bytes occupy 1466923 raw
bytes, saving five bytes across 11 pairs. Block-local and
whole-stream counts total 183398 and 183371. Each pair
retains its own row. All 26 outputs, wrapped with the
expected plaintext’s checksum for the test, decoded
byte-for-byte with GNU gzip 1.14.

Prepare the [raw fixtures](Corpus.md) and run from the
repository root.

```bash
set -eo pipefail
lake build SpliceStudy Pipe
lake exe SpliceStudy --oracle | grep '2056 packing optima, 288 payload joins, 112 savings on 256 phase cases'
lake exe SpliceStudy .lake/splice | cmp - Research/Data/SpliceTests.csv
for f in .lake/splice/*.gz
do
  .lake/build/bin/Pipe gzip 8192 65536 < "$f" | cmp - "${f%.gz}.bin"
done
export LC_ALL=C
.lake/build/bin/SpliceStudy .research-cache/joins-fixtures | cmp - Research/Data/SpliceTests.csv
.lake/build/bin/SpliceStudy .research-cache/joins-corpus .research-cache/corpus/*.bin | cmp - Research/Data/SpliceCorpus.csv
for f in .research-cache/joins-{fixtures,corpus}/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
done
```

## Handoff and negative results

The Lean path retains input bits, piece data, token lists
and packed output. Expect storage proportional to compressed
length plus token count, including one token per stored byte.
A bounded numeric reservoir does not bound this allocation.
The scanner visits each piece once, with additional bounded
header lookahead and linear passes to copy, measure, reverse
or repack the piece data. Implementations should retain
ranges into stable input buffers, accumulate summary values
at item transitions and avoid materializing stored tokens.
Use checked arithmetic for bit positions and credits.

An earlier carry flush held the old buffer through the
drain to read a counter afterwards. The compiled Lean
ownership pattern could trigger repeated array copies.
The final code takes the state apart before writing and
proves `flush_eq` against the direct definition. The corpus
differences in modeled insertions alone are too small to
justify a choice between these implementations. If the bit
phase is already zero, grafting whole bytes except for flag
edits deserves a separate cost comparison.

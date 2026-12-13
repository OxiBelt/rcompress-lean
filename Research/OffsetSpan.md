# The alphabet can be much wider than the state table

[RFC 8878 §3.1.1.3.2.1.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2.1.1)
permits a decoder to limit offset codes. The earlier Lean column
chose a maximum of 31. This research lifts it for the composed
decoder, packet driver and formatted dictionary. The predefined
distribution is unchanged. The static price optimizers still
state their own, typically much smaller, representability domains.

## Specification change

`Zstd.Seq.Column.symbols` is an optional alphabet bound. LL
and ML use 36 and 53 positions respectively. The general OF
column uses no fixed bound. An RLE symbol is still encoded in
one byte. A normalized column must have an independently valid
finite distribution with the specified accuracy log limit and
at least two active positions. `ColumnSpec.normalized` quantifies
over a finite ceiling. For a restricted column this ceiling is
fixed by the configuration. Keeping a prior table still requires
one to be present. `column_iff` proves equality of table and
exact remaining bytes. `widen` embeds every successful
`ofThrough N` column read into the general one. This preserves
the old successful column semantics including unused symbols.

A high symbol in a table does not authorize a distant copy.
A selected symbol j still needs j extra bits. `Seq.offsetRoom`
bounds that demand by available entropy bits and the offset
value by 2^(j+1) − 1. Execution separately requires actual
history and the specified window rule. These are distinct gates.

## A sharp bound from the description bytes

All declarations in this section live under `Zstd.FSE`.
For a successful description consuming B bytes, count explicit
positions including zero frequencies up to exhaustion of the
normalized mass. Then

    positions ≤ 12B − 19.

The Lean bound saturates at zero for insufficient input.
`DescriptionSpec.bound` proves this inequality independently of
the reader. `readAny` can therefore use the currently supplied
byte count, including a possible tail, as a conservative way to
derive finite recursion credit. The reader still returns the
exact tail.

Let a count nonzero frequencies, z the total two-bit groups
in the zero-run fields and u the bits used for nonzero counts.
A group can add at most three positions including the leading
zero of the run (`zeroGroups`). Thus there are at most a + 3z
positions. There are four log bits. If z > 0 there is at least
one zero-frequency marker, consuming at least two additional
bits. The remaining charge is at least u + 2z.

The crucial detail is the first nonzero frequency, even if
zero runs precede it. It is read at mass at least 32. It
consumes at least six bits or consumes five and leaves at
least four mass units. `fieldUse` proves this dichotomy from
the truncated binary coding rule. `Active.add` propagates lower
bounds for smaller masses, proving u ≥ 2a + 2, u ≥ 7 and
u ≥ 9 if a ≥ 3, for initial mass at least 32 and a ≥ 2.
`Counts.splitBill` combines these constraints with the zero
groups. Integer rounding in 8B yields the stated limit.

The matching family has log 5, first frequency 31, a run of
3(4B − 7) zero frequencies and a final −1. The tag,
first frequency, zero marker and last frequency cost
4 + 6 + 2 + 1 bits. Each two-bit group gives three positions.
One bit of padding fills the last byte. `Wide.model`,
`Wide.sizes` and `Wide.sharp` cover every B ≥ 2. The
last label is 12B − 20. It occupies state 31 while state zero
carries label zero (`Wide.slots`). `Wide.highest` makes the
entropy decoder actually select the high symbol, using a
correspondingly large field. No claim about a matching huge
history is needed for that syntax theorem.

## A sharp bound inside a compressed block

A fresh normalized OF description in a compressed block needs
at least four bytes elsewhere in the payload. These are the
literal header, sequence count, compression modes and at least
one byte containing the reverse marker. LL and ML can both
reuse prior tables. Since the block limit is at most 131,072,
B ≤ 131,068. Applying the description bound yields 1,572,797
positions, hence largest index **1,572,796**. `Seq.fresh`
propagates this property through all blocks starting without
prior entropy state. `frameSpan` accepts any adequate
preexisting ceiling, which matters for external dictionaries.

`Wide.least` proves the least uniform exclusive ceiling. The
stream begins with four literal Z bytes. An RLE-coded sequence
with zero literals uses offset value one to copy three more
bytes. This seeds the LL and ML tables and updates the repeat
history. The last block reuses those two tables and transmits
the extreme offset distribution. It also uses the low label
for a valid three-byte copy. The high label is live in the
table even though this body does not request it. `Wide.valid`
and `Wide.allPackets` cover B from 2 to 131,068 and every
packetization.

The largest fixture has 131,098 input bytes and ten output
bytes. Its SHA-256 is
`f3044763d3bea04135555577b81794ff1eaecdc05f4435c7f0f51d3c57107168`.
The frame limit does not apply to an out-of-band dictionary.
The byte-count theorem does apply to each dictionary table.

## Reproduction and controls

```bash
set -euo pipefail
lake build SpanStudy Pipe
lake exe SpanStudy --oracle | cmp - Research/Data/SpanOracle.csv
lake exe SpanStudy --vectors .research-cache/spans | cmp - Research/Data/SpanVectors.csv
lake exe SpanStudy --maximum .research-cache/largest
.lake/build/bin/Pipe zstd 1 10 < .research-cache/largest/maximum.zst | cmp - .research-cache/largest/maximum.bin
set -euo pipefail
export LC_ALL=C
r=.research-cache/spans
{
 echo 'name,result,emittedBeforeFailure'
 for f in "$r"/*.zst
 do
   base=${f%.*}
   if zstd -qdc "$f" > "$r/decoded" 2>"$f.log"
   then
     cmp "$r/decoded" "$base.bin"
     echo "${base##*/},equal,0"
   else
     grep -q 'Decoding error' "$f.log"
     echo "${base##*/},rejected,$(wc -c < "$r/decoded")"
   fi
 done
} |cmp - Research/Data/SpanCLI.csv
```

The [dynamic program](Data/SpanOracle.csv) tracks remaining bits,
remaining mass and required active positions (0, 1 or 2). It
tries every signed frequency transition and every feasible
number of zero groups, taking the largest possible run at that
group count. Shorter runs leave the same mass, bit budget and
active requirement and cannot increase the optimum. The
calculation uses the code price directly. It does not call
the description parser or the bound to construct its result.
For logs 5 through 8 and budgets through 16 bytes the envelope
matches the proof. At a single byte a zero result means no
solution.

[The vector runner](Data/SpanVectors.csv) checks all 256 RLE
symbols with tails, fixed-cap and general columns, exact
whole and incremental outputs, truncation and insufficient
credit. The second control family uses two distinct OF symbols
in the body. Both families straddle 31 and 32 at equal byte
lengths. [Zstandard CLI 1.5.7](Data/SpanCLI.csv) accepted all
11 controls at or below 31 and rejected all 17 above it. On
the separate maximum frame the CLI released seven bytes before
failing. Lean also emits seven provisional bytes if total
credit is reduced to nine, then rejects. Never commit provisional
bytes as a successful file. The external behavior is compatible
with a restricted implementation profile.

The [Canterbury checks](Corpus.md) passed with the generalized
whole-file and 4,096-byte packet readers at levels 1, 3, 9, 19
and the separate window-log 14 setting. The one-byte reader
also passed both [dictionary fixtures](ZstdDecoder.md).

## Handoff

Distinguish table size, occupied positions, largest label and
the amount of history used. The OF table has at most 256 cells.
The dense prototype can allocate over 1.5 million frequency
positions for a single 128 KiB block. Its frequency list,
mass and rank arrays scale with the span. The bound provides
finite credit, without making dense storage a good deployment
choice. A sparse replacement should preserve the increasing
order of active symbols, reverse placement of −1 entries,
occurrence ranks and original labels. Validate the entire
alphabet even if its largest symbol never occurs in the body.
A caller choosing a smaller implementation ceiling must
report that constraint explicitly.

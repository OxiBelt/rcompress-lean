# A separate DEFLATE length-258 reading

The [RFC 1951 length bands](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.5)
give symbol 284 a range of 227 through 257, leaving its
last extra pattern unused. Symbol 285 represents 258.
Both gzip and pigz accepted the [extra-31 test](Registry.md).
This study investigates that additional reading **only**
in `RCompress.Deflate.Variant`. Ordinary DEFLATE and
both wrapper entry points retain their existing rules.

## One-pass recognition

For symbol 284 use one five-bit low-first read and add
227 without a final range check. For every other symbol
use the ordinary band reader.
[AliasBand](../RCompress/Formats/Deflate/AliasBand.lean)
proves equivalence with a relation admitting the original
bands and one extra case. A truncated offset still fails.
[AliasItem](../RCompress/Formats/Deflate/AliasItem.lean)
defines an independent extension of the item grammar.
It accepts the old spelling or a 284 leaf followed by five one bits
and an ordinary distance encoding. Both the length and
distance leaves must be active.

[AliasRead](../RCompress/Formats/Deflate/AliasRead.lean)
proves exact consumption for this grammar with arbitrary
input suffixes. There is no fallback on an unrelated
failure. [AliasOccurrence](../RCompress/Cost/AliasOccurrence.lean)
proves the exact difference between the readers on every
alphabet. Every original success survives, and every
additional success spells a length-258 copy by the new
case. The item parser does not yet certify the available
history or output budget. Those are execution conditions.

## Cost and regression

For the fixed alphabet both length leaves cost eight
bits. The alternative always costs five extra bits with
identical distance data. A fixed writer should retain
285. A dynamic writer encounters a different problem,
since one of the two symbols might not exist, or their
widths might differ by more than five.

Run `lake exe DAliasStudy`. Test all 32 offsets of
symbol 284 and all five proper truncation lengths, then
compare both length-258 readings at every legal distance
with an eight-bit tail. Both reserved distance codes are
rejected. The [30 per-band totals](Data/DAlias.csv)
come to 819,204 strict bits and 983,044 alternative bits
for the 32,768 isolated copies. The 163,840-bit difference
is exact. This is neither an elapsed-time result nor
a new interoperable encoder default.

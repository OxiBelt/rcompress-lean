# Normalizing internal fields of a complete Zstandard series

## Validation boundary

[ProjectionMeaning](../RCompress/Formats/Zstd/ProjectionMeaning.lean)
threads the [block policy](ZstdBlockPatch.md) through the
history, repeat offsets and entropy tables, then through
dictionary selection, content size, checksum and concatenation.
Under the first-byte count rule this independent relation
equals the original stream relation. Under the numeric
rule it additionally admits [two-byte zero counts](ZstdSequenceCounts.md)
only when the rest of that sequence section is empty.

`Compact.project` checks physical syntax. It requires
nonempty outer input and a complete series of properly
framed records. Its job is to rewrite internal fields.
It can succeed on a stream with a checksum error or a
malformed entropy payload. Keep its result untrusted
until normal decoding or an equivalent check succeeds.
Do not treat an external decoder's choice of count rule
as a substitute for selecting a policy.

## Construction

[ProjectionWire](../RCompress/Formats/Zstd/ProjectionWire.lean)
recovers each original standard frame header by re-parsing
a peek of at most 18 bytes and subtracting the unread length.
This preserves nonminimal field widths, explicit zero
dictionary IDs and the unused flag bit. Keeping a received
unused bit is a lossless transducer choice. An independent
encoder constructing a fresh frame should clear it. Rebuild
block headers for the adjusted lengths, retain unchanged
payload slices and restore exactly the old checksum field.
[ProjectionFrame](../RCompress/Formats/Zstd/ProjectionFrame.lean)
proves the new frame syntax and the untouched skippable bytes.

[ProjectionSeries](../RCompress/Formats/Zstd/ProjectionSeries.lean)
uses [one initial length budget](ZstdCollector.md) and
allows at most ⌊input length / 8⌋ frame visits. The parsed
output frames are the pointwise images of the input frames.
[ProjectionExact](../RCompress/Formats/Zstd/ProjectionExact.lean)
proves this consequence for every policy and byte budget.

```text
bind (project firstByte xs) (decode cfg k) = decode cfg k xs
```

This covers all failure cases, including incompatible
dictionaries and insufficient output credit. It makes no
claim about identity of diagnostics or provisional output
before failure. `decodeWith` implements either policy and
is sound and complete for the corresponding relation.
The [length and stability proofs](../RCompress/Cost/ProjectionLimit.lean)
give at most three bytes saved per compressed block and
idempotence of the whole rewrite on any successful projection.

## Experimental evidence

Run `lake exe ZProjectStudy`. The [360 examples](Data/ZProject.csv)
mix a standard frame with two skippable ones containing
misleading count patterns. Standard headers use 18 bytes.
Both values of the unused bit are intentional decoder
tests. Each standard frame has a content checksum and
an explicit size. Where needed, an earlier block supplies
the literal tree. Under the numeric policy 52,248 input
bytes became 51,456 bytes producing 46,152 output bytes.
Each result exactly matched an independently assembled
short spelling. The source catalogue is deliberately
nonminimal. It does not estimate expected savings on
existing compressed data.

Run `lake exe ZProjectStudy --oracle`. The
[3,915 probes](Data/ZProject.txt) cover every proper byte
prefix and single-bit substitution on six source series.
2,366 still had valid outer syntax. Only 614 decoded
under the ordinary policy and test budget. All default
outcomes agreed and all successful projections were stable.

## Handoff

An indexed loop needs a block extent, optional short local
headers and the cursors for unmodified ranges. The decoder
can verify the new wire with existing tables and parameters.
Use checked offset arithmetic, and preserve next-frame
bytes at every boundary. This list prototype materializes
the input and rewritten wire. It does linear outer framing
and copying work, with recursive continuations and intermediate
lists. It has no theorem of in-place safety, bounded streaming
allocation or hardware performance.

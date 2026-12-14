# Exact literal validation without producing symbols

## Pipeline and proof boundary

[WidthStream](../RCompress/Formats/Zstd/Huffman/WidthStream.lean)
derives a one-code engine from a book. Every book satisfying
the wire description uses the [threshold lanes](ZstdThreshold.md).
A synthetic book supplied through the dictionary interface may
satisfy only the more general Kraft bound. Preserve the ordinary
symbol lookup and byte-range check in that case.

A tail loop consumes exactly the declared number of codes. Use
the existing reverse stream reader to locate the end bit.
A valid lane must exhaust all bits. In
[WidthFour](../RCompress/Formats/Zstd/Huffman/WidthFour.lean)
the four-way case reads the three two-byte jumps, enforces the
six-symbol minimum and checks four independent stream lengths.
All four reuse one engine. See [RFC 8878 §3.1.1.3.1 with verified
corrections](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html#section-3.1.1.3.1).

[WidthPool](../RCompress/Formats/Zstd/Literals/WidthPool.lean)
handles the raw, run, fresh and treeless forms. A fresh book
must itself pass validation, including its explicit or FSE-coded
weights and omitted final weight. A treeless block requires an
existing book. The new pool reader returns size, full next book
and the untouched suffix, with exactly the same acceptance and
values as decoding the literal pool and taking its length.
The implementation keeps full books to preserve the existing
tracks interface. Only the per-stream decision path omits symbols.

[WidthVisit](../RCompress/Formats/Zstd/WidthVisit.lean) replaces
one block step of [Inspect](ZstdInspect.md). The equality holds
for every step, hence also for the entire size reader, even on
failure. The checksum branch continues to regenerate and hash
output. This design is most useful when validating an unchecked
archive or preparing an independently checked rewrite.

## Costs and evidence

For each compressed literal pool, charge the same header, weight
description and sequence work. Instead of generating the literal
list, charge one row construction per section, a window peek
per symbol and at most ten variable byte comparisons per peek.
There are no writes of decoded symbols by this validator.
The reverse bit lists, tree metadata and sequence vectors remain.
A raw pool is available directly in the input, so little is
saved by omitting it. For RLE avoid even a replicated list.
A future port can carry a compact row across treeless sections
when it does not need to switch to full decoding. The prototype
recompiles on each such use.

`lake exe ZWidthStudy` checks 56 two-block frames with a fresh
then reused book, regenerated sizes zero through 30 and four-way
cuts starting at six. Test every prefix of the block payloads,
including variants with a stream byte cleared and no prior book.
[Results](Data/ZWidthChecks.txt) cover 4,866 queries including
564 successes. Full-frame budget tests also check equivalence
with split replay.

After preparing the [projection fixtures](ZstdProjection.md)
run `.lake/build/bin/ZWidthStudy .research-cache/corpus/*.bin`
in a C-locale shell. The [per-input counts](Data/ZWidth.csv)
use both original and synthetic checksum-free headers. Check
size, one-byte-short credit and original output. The 44 external
bodies contain 722 single-stream and 1,217,834 four-stream
literals for 6,437,246 actual Huffman code bits. Relative to
materializing literal symbols in a size-only analysis, the
width reader omits 1,218,556 symbol list elements on these
checksum-free versions. It still performs up to 12,185,560
variable lane comparisons. These operations have different
units. There is no measured throughput result.

The observed 124 fresh books gave 124 distinct full width
arrays when counting within frames, and the same count of
signatures. Nine sections explicitly reused a prior book.
A signature cache seeking **additional** cross-book hits inside
these frames would have saved nothing. The eleven block-local
Lean bodies contain 394,189 raw literals and no Huffman
sections, so this candidate has little to offer them.

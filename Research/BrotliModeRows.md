# A phase-independent Brotli meta-block program

## Invariant

A row retains the exact bit spelling of the meta-block header.
Its payload is one of three objects.

- Empty ending
- Aligned bytes, either metadata or uncompressed literals
- A [two-mode coding header](BrotliControlBridge.md) and the
  original command bits

A row stores no source alignment. Serialize the header and then
regenerate the zero fill immediately before every aligned byte
span at the target position. Emit the correct coding header for
the chosen grammar. An adjustment to the distance fields can
change alignment again *after* an earlier pad, even though the
command bits remain unchanged. The [first-pad shortcut](FirstAlignment.md)
alone is insufficient for this transformation.

[ModeRow](../RCompress/Formats/Brotli/ModeRow.lean) defines
`Compatible` independently using the original coding and body
relations plus the active distance support predicate. Every
ordinary payload qualifies. The large-window case can contain
active leaves out of the ordinary range. Even if unused they
prevent reconstructing the same book. `compatible_iff` proves
the precise scope of the representation in both directions.

[ModeProgram](../RCompress/Formats/Brotli/ModeProgram.lean)
composes rows into finite last-terminated programs. The
corresponding source relation `Portable` is equivalent to
rendering such a program. Every program has at least one row,
at most as many rows as rendered bits, and a peak address
requirement bounded by the final output size. Subject to
[exact address stability](BrotliAddresses.md) at fixed sources
and context tables, the *same program* is valid in the new
window and mode with the same final history and sites. The
proof connects command grammar equality to all three copy
rules in [BodyBridge](../RCompress/Formats/Brotli/BodyBridge.lean).

## Execution

[MeasuredBody](../RCompress/Formats/Brotli/MeasuredBody.lean)
recovers the exact maximum for every finite command trace.
A proposed nonprogressing first step contradicts the
completeness theorem for the underlying unmeasured reader.
This covers zero-byte transforms without adding a command cap.

[ReadSection](../RCompress/Formats/Brotli/ReadSection.lean)
and [ReadModeRow](../RCompress/Formats/Brotli/ReadModeRow.lean)
give a total reader. On success the parser certifies the
history, its output budget, row, peak and exact suffix.
The converse reconstructs the parse from a valid row
and sufficient credit. `reread` gives the same recovered row
after changing mode, admissible window, alignment and suffix.

`lake exe BInterStudy` checks [80 source rows](Data/BInter.csv)
over all eight bit offsets in both modes. Each has sixteen
destination combinations. The decoder oracle is `readMeta`.
A five-bit trailer detects overreads. All 1,280 edits preserved
the history and trailer and reconstructed the exact original
spelling. There were 400 shorter, 400 longer and 480 equal
length results. Unmodified forwarding failed 800 comparisons.
All 3,048 shorter-prefix or insufficient-credit checks failed
as intended. Eight additional large-mode rows decode to three
copies of byte 65 but fail transport because of unused symbol 64.

A port can forward an unchanged span with a source cursor pair.
Per coded row, budget the active parser state, up to 256 book
recipes, two phase counters and a peak. A reusable whole-file
program additionally retains the row list and backing input.
The Lean reader materializes bytes and command bit lists and
uses tail lengths. It has no constant-space claim. Releasing
rows before checking the global address condition would require
a prevalidated source or a transactional sink.

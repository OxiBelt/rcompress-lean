# Handoff · Shared Brotli dictionary and stream

The model follows [RFC 9841 §§3–7](https://www.rfc-editor.org/rfc/rfc9841.html#section-3)
and reuses [ordinary Brotli's wire relation](BrotliStreams.md).
The extension flag and serialized dictionary limit are explicit.
This layer covers standalone dictionaries and compressed streams.
Container resolution has separate obligations.

## Counted parsing

`Wire.ByteGrammar` pairs a relation on a finite sequence of bytes with
a parser returning a value, a consumed count and an untouched suffix.
Every production proves that these observations correspond to exactly
one prefix. Composition adds counts. `capture` takes the original
prefix of that length. This supports exact header copies, including
nonminimal integer spellings, without traversing the remaining bytes.
`bounded` checks an entire length-delimited child. `Sequence` is an
independent repeated-word relation. `Canonical` describes fields that
have exactly one legal spelling for each valid value.

`Varint.Spells` uses base 128 in little-endian digit order. Each
continuation adds its low digit to 128 times the remaining value.
`read_iff` allows at most the supplied number of groups. The RFC
grammar uses nine, which implies a bound of 2⁶³−1. A continuation
on the ninth byte is invalid. The grammar admits redundant high
zero groups because §4 specifies continuation and length without
a minimal-width requirement. `put_spec`, `size_iff` and `shortest`
prove the minimal writer. The width is the least **positive** k
such that x < 128ᵏ, including a one-byte zero. `reverse_iff` proves
the suffix form for footer fields. The current reverse helper
reverses the entire list, so use it only on isolated footer content.

## Dictionary representation

The entry point is `RCompress.Shared.File`. Keep the raw file structure
until validation completes. A magic of 91 00 in hexadecimal is followed
by the LZ dictionary length and bytes, word lists, transformation lists
and a conditional map. Multi-byte fields are little-endian per
[§1.5](https://www.rfc-editor.org/rfc/rfc9841.html#section-1.5).
`File.Valid` is independent of the reader. `read_iff` checks both
directions against `WireWord`, including all accepted lengths and no
trailing bytes. `roundtrip` works for every valid file. `minimal`
proves that serializing the same file can only remove redundant groups.
Treat `put` as a writer for validated data.

| Component | Representation and invariants |
|---|---|
| LZ dictionary | `maxPrefix false` is 2²⁴−16 and `true` is 2⁶²−16. These are format caps. Apply a smaller independent budget before large allocations. |
| Words | Up to 64 lists. Each has 28 depths for lengths 4 through 31. Zero means no words. Other depths through 15 imply a power-of-two population. `Words.extent` bounds data by 16,056,320 bytes per list. |
| Stringlets | Store 0–255 nonempty strings each at most 255 bytes, followed by one implicit empty string on the wire. Require the terminator at the exact end of the two-byte length field's payload. A zero inside a nonempty byte string is data. |
| Recipes | Up to 64 tables, each with up to 255 triplets in prefix, suffix, operation order. The terminal string is a valid index. Tags 21 and 22 require a parameter array for every entry. Other entries in that array must have parameter zero. No array appears without a shift. |
| Bindings | With no custom lists, the implicit combination is built-in words and transforms. Otherwise 1–64 explicit combinations, where an index equal to the count selects the corresponding built-in list. A context map, if enabled, has 64 in-range indices. |

The [transform semantics](BrotliDictionary.md) include case changes,
omissions and limited sign extension for shifts. `Recipes.shift_present`
and `no_defaults` show that accepted inputs provide every needed value.
`dispatch` proves that valid indices select a custom entry or the
count sentinel. `Tables.well` and `File.compiled_valid` bound each
compiled list. The selected context becomes first, followed by the
others in original order. `File.order` proves permutation and totality
on every valid context. Never duplicate a selected dictionary in the
fallback order. For one length and one combination, capacity is at
most 32,768 × 255 = 8,355,840 addresses. A transformed word produces
at most 31 + 255 + 255 = 541 bytes. Empty transformed words still
require the [silent-progress rule](BrotliReplay.md).

The proof bounds logical data, counts and result sizes. The list
prototype allocates input and output, compiles the word and transform
lists before resolving bindings, and implements prioritization by index
selection and erasure. A production design should share immutable
tables between combinations. Reordering and searching up to 64 entries
per reference is a candidate for elimination by cumulative capacities.

## Standalone stream and one-reference writer

`Shared.decompress_iff` composes the serialized dictionary relation
and the extended bit grammar under an output cap. A stream may still
use an ordinary window. Extended WBITS consumes 14 bits, including
the reserved zero, and may declare 10 through 62. Active distance
symbols must satisfy the maximum-extra-value check even if unused.
`window_roundtrip` handles every valid header and accounts for its
length at the first alignment boundary.

`Shared.One.emit n d len` is a compressed last-block writer. It uses
one zero-insert command, one explicit distance, and singleton books.
`ordinary` proves that a no-postfix, no-direct distance from 1 through
67,108,860 fits the ordinary distance alphabet. `spec` lifts a
single legal copy action into a stream. `static_stream` specializes it
to a static dictionary lookup with context zero. Use the transformed
size for MLEN and the base length for the command.

For prefix references from empty history, the positive distance d
selects the last d bytes of the external LZ dictionary. For length n,
copy at most d bytes, then repeat the sequence if needed. `spill`
proves that the two pieces equal the pointwise periodic lane model.
`periodic_roundtrip` proves the serialized dictionary plus compressed
message result for lengths 2 through 2²⁴ and legal d. `small_wire`
bounds this message by 16 bytes including padding. It excludes dictionary
distribution. A full message used as its own prefix is a test fixture,
not a standalone compression gain. The writer is constant-work given
an established match. Searching for and confirming that match, loading
the dictionary and writing the output remain costs.

## Reproduction and interoperability

`lake test` includes all operation identifiers, 255 strings and
transforms, truncated and redundant fields, missing or forbidden
parameters, bad indices, implicit bindings, custom shifts, cross-list
distances, spills and stored windows 10 through 62. The custom example
in `RCompress.Experiments.SharedVectors` selects a second dictionary
before the first, then overflows into the base dictionary. The CLI
accepts raw prefix files only. Serialized custom dictionaries were
checked inside Lean. See [the corpus protocol](Corpus.md#shared-brotli).

**Divergence.** The ordinary Brotli 1.2.0 command-line decoder with
an explicit raw dictionary rejected all 11 copies crossing from the
dictionary into the window. It accepted all 11 equal-length copies
ending at the dictionary boundary. Preserve the [§3.2 continuation
rule](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.2) in
the reference model. Treat the following as evidence about these
vectors with this decoder version. They do not establish the behavior
of every implementation.

| Dictionary | Hex wire word | Lean | CLI |
|---|---|---|---|
| AA | 22 00 00 00 04 40 00 12 10 | AA | Rejected |
| AA | 22 00 00 00 04 40 00 12 50 | AA | AA |
| xy | 20 00 10 41 42 43 31 00 00 00 02 20 04 09 09 | ABCxyAB | Rejected |
| xyAB | 20 00 10 41 42 43 31 00 00 00 02 20 04 09 49 | ABCxyAB | ABCxyAB |

The first pair differs in one bit. The distance is 1 or 2 for a
two-byte command. The next pair first stores ABC. A distance of 5
with dictionary xy copies two external bytes, then AB from history.
A control with distance 7 and dictionary xyAB copies four external
bytes. Both end with the same output. A portable encoding should
investigate splitting at the dictionary boundary. The theoretical
bound for one command does not establish portability.

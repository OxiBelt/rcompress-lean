# Handoff · Shared Brotli framing syntax

The source is [RFC 9841 §8](https://www.rfc-editor.org/rfc/rfc9841.html#section-8).
The fetched [RFC text](https://www.rfc-editor.org/rfc/rfc9841.txt)
has SHA-256 `88711e3f33ad7e3e9e7f1c35b60cd8c85095bfe7fab9555dcc9154caa0537042`.
All names below are in `RCompress.Container` unless qualified.

## A standards conflict

[§8.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.1)
specifies that bit two enables metadata, multiple resources and the
mandatory final footer. [§8.4.11](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.11)
agrees on the footer. The final two rules of
[§8.4.12](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.12)
invert that meaning. `incompatible` proves no Boolean value of footer
presence satisfies both readings for the same flags. The
[RFC Editor registry](https://www.rfc-editor.org/errata.json) checked
on 2026-12-12 included no RFC 9841 entry. The fetched register had
SHA-256 `560a52263757cb9b231f3df4c3df20d2c6dd6ec0aabb3bf814216590eb177234`.
Recheck it before changing the interpretation.

`Convention.main` follows §§8.1 and 8.4.11 and is the writer
default. `Convention.ordering` allows explicit investigation of the
last ordering paragraph. `Convention.inverse` proves both encodings.
Never auto-switch to the other convention after an error. Reject any
nonzero version in the low two bits. Retain the high five bits, whose
values are unspecified. Writers clear them.

## Contract and field boundaries

`Frame.parse_iff` gives a bidirectional syntax theorem. A framing
word has a four-byte signature, one version-compatible flags byte
and a sequence of completely parsed chunks. This relation intentionally
does not decide resource legality. Use the separate layout, codec and
content checks before consuming resources. A valid syntax fixture may
still contain inconsistent checksums, impossible offsets or broken
continuations.

| Component | Invariant and proof |
|---|---|
| Byte series | `Wire.ByteGrammar.series_iff` and `sequence_bound` prove tail-loop correctness and at most one record per input byte given positive record length. |
| Dictionary references | `Ref.valid` recovers the exact flags and typed source, including the 32-byte hash form with type 3. `refs_valid` and `ref_bound` enforce at most 15 prefix and one serialized reference. The additional embedded prefix check needs resolved bytes. |
| Codec | `Codec.valid` and `Codec.written` cover raw, keep, Brotli and Shared Brotli. Only compressed codecs carry the uncompressed size. |
| Content headers | `Flags.canonical` restricts hiding to whole and first, and resource hashes to whole and last. `Kind.valid` and `Header.valid` check tags and extra fields, including repeat tags 1 and 6. |
| Padding | `Piece.parse_iff` covers length zero without a type byte and nonzero length where every enclosed byte is zero. |
| Directory | `Directory.parse_iff` recognizes a repeat pointer followed by exact pointer, span and copied-header records to exhaustion. Each entry costs at least two bytes. |
| Footer | `Footer.parse_iff` requires two reversed integers in size-then-directory order. `Footer.Word.valid` bounds the body by 2–18 bytes. |
| Metadata | `Metadata.parse_iff` checks paired uppercase ASCII for arbitrary user data. The only recognized lowercase fields are id and mt, each at most once in leading metadata or its repeat. Each field costs at least three bytes. |
| Resource names | Use Lean's `ByteArray.IsValidUTF8`. Names remain data. This laboratory does no path extraction. |
| Modification time | `MetaField.time_roundtrip` proves little-endian two's-complement microseconds for the complete signed 64-bit interval. |

Use `Frame.roundtrip` for writable pieces. A writable piece satisfies
its syntax and has a body length below 2⁶³. `Piece.item` computes a
canonical content header. `Frame.put` generates shortest chunk lengths
and canonical footer/directory integers, preserving supplied content
header spellings. Recompute all positions and copied headers for a
new serialization. Merely normalizing integers in a file can move
the referenced chunks.

## Exact positions

The declared chunk length excludes its own varint. Record the original
length bytes and the exact content header consumed before the payload.
`Chunk.content_prefix` proves that their concatenation is exactly
the input prefix, including legitimate redundant varint groups.
A central directory must compare to this spelling. Comparing re-encoded
field values alone can miss a different byte count.

Each chunk costs at least one byte and at most 2⁶³ + 8. `Frame.WireWord.count`
bounds the number of chunks by file length minus five. `size_eq` proves
the final offset. `spans` identifies a split of the original file at
each recorded absolute offset. `ordered` proves nonoverlap for every
pair of entries. `offsets_eq` justifies the tail-accumulating pass.
Lengths are mathematical naturals. A future fixed-width implementation
needs separate proofs for adding a length to an arbitrary nonzero
offset.

The current pipeline materializes chunk bytes and a list of entries.
The count and payload bounds do not imply a bounded streaming working
set. Use separate output and allocation policies. Report acceptance
as a syntax result until all semantic checks succeed.

## Reproduce

`lake test` runs `Checks/Framing.lean`. It exercises every container,
data and reference flag byte, all four codecs, all eleven chunk types,
redundant field lengths, maximum reference counts, signed timestamp
endpoints, UTF-8 errors, mixed and unknown field names, boundaries of
both reversed integers and 8,192 consecutive zero-length padding chunks.
`Experiments.Box.syntaxPieces` includes an intentionally unrelated
directory and digest. It is useful as a grammar test and a negative
extraction case. These are independent Lean vectors. No external
container implementation is assumed.

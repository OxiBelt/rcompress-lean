# Handoff · zlib and gzip

## zlib

`RCompress.Zlib.Header.read_iff` enforces compression method 8,
CINFO through seven, and FCHECK divisibility by 31. The two level bits
are hints. A valid header with FDICT requires a supplied dictionary
whose full [Adler-32](Checksums.md) matches the big-endian DICTID.
The dictionary may be longer than the window. Its identifier covers
the whole value before history retention. If FDICT is absent, decoding
starts with an empty history even when the caller supplied a dictionary.

`Zlib.read_iff` proves the [RFC 1950](https://www.rfc-editor.org/rfc/rfc1950.html)
wire fields, [DEFLATE](Deflate.md) output under the advertised distance
limit, big-endian checksum of output alone and precise suffix.
`Zlib.decode_iff` is the strict single-stream helper. `wrap_valid`
accepts independently verified DEFLATE payloads and emits a 32 KiB
header. `roundtrip` and `Experiments.Wrappers.seeded_roundtrip`
exercise absent and required history. The caller chooses the application
dictionary policy by providing a dictionary or none. DICTID equality
does not establish unique content.

## gzip

`RCompress.Gzip` follows [RFC 1952](https://www.rfc-editor.org/rfc/rfc1952.html).
The header retains FTEXT, MTIME, XFL and OS and rejects reserved flags.
Optional extra bytes, the Latin-1 name and comment are consumed in
order. A present FHCRC covers all preceding header bytes and is the
low 16 bits of the reflected CRC-32. No text is interpreted as a path.

`readExtra` skips precisely XLEN bytes. This preserves compatibility
with unknown subfields. `subfield_iff` independently validates a subfield,
its little-endian length and its nonreserved second ID byte when a
caller chooses to interpret extra data. The metadata fixture uses
0x41 and 0x70 in agreement with
[verified erratum 7517](https://www.rfc-editor.org/rfc/inline-errata/rfc1952.html).

`member_iff` recognizes a single member and returns the exact suffix.
Each member has independent DEFLATE history and CRC state. The trailer
requires little-endian CRC-32 and output length modulo 2³². Valid files
are nonempty lists of members with no unmatched suffix. `decode_iff`
charges a cumulative output budget. `Many.append` proves file composition.
A minimum of 18 bytes per member provides a conservative fuel bound,
including optional fields and before charging the DEFLATE payload.
A failed later member fails the complete call. A transport emitting
bytes before final verification must document that provisional output.

## Encoding and testing

The two baseline `encode` functions use the proved stored fallback.
`wrap` accepts compressed alternatives via the same proof boundary.
The checksum choice is fixed 5,552-byte Adler reduction and slicing by
four for CRC. See [the checksum study](Checksums.md) for exact assumptions.

Run `lake test` for every truncation of short external vectors, optional
fields, header and content corruption, bad length, missing and wrong
preset bytes, the cumulative limit, strict suffix behavior and member
concatenation. The [corpus protocol](Corpus.md) covers the independent
tools in both directions and the all-member concatenation.

The model is a whole-input evaluator. Header strings can have variable
length and the reference materializes their bytes. Parsing each remaining
byte suffix through the bit-list helper repeatedly traverses that suffix
for long concatenations. Future implementation work should use cursors
and bounded incremental state, with exact suffix and checksum invariants.

## Streaming follow-up

[HeaderScans](HeaderScans.md) proves bounded readers for zlib setup and gzip metadata skipping, including a reversible gzip checkpoint.

[StreamingWrappers](StreamingWrappers.md) composes these stages with integrity and payload checks. It includes concatenated gzip members and proves the tighter 20-byte member minimum.

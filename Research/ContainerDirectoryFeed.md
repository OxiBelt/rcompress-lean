# Consume a directory without assembling its body

The central directory body after its type byte
begins with the first repeated metadata address.
Only the remainder consists of complete directory
rows. See [RFC 9841 §8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10).
[DirectoryFeed](../RCompress/Formats/Container/DirectoryFeed.lean) hands the pointer result directly to the
[dependent row series](ContainerRowSeries.md).

## One transition between readers

In the first phase the consumer carries the
original directory address, earlier unmatched
entries and an unfinished varint. When the field
terminates, retain its numeric value and start
processing rows. The right-hand state does not
also store the original input queue as a separate
field. Match earlier observations, collect only
later promises and reject a premature end with
unmatched observations. An empty series is valid
when the earlier side is empty.

The generic handoff theorem covers a terminator
and subsequent row bytes in the same packet.
`packet` compares the final result with ordinary
parsing on the flattened bytes followed by the
original announcement. A second directory or a
prior mismatch refuses immediately. `complete`
reduces a correctly parsed first directory to
prefix removal. The incoming row grammar admits
empty headers. Future row consistency still
depends on the later source.

No full encoded body or complete temporary list
of parsed entries is required. The earlier queue,
in-progress row and remaining advertised rows
still have costs. The caller must supply exactly
the directory body and check surrounding chunk
and archive rules separately.

## Replay

[QDirStudy](../QDirStudy.lean) compares shortest and deliberately
nine-byte spellings on row counts through 256.
It changes pointer and header bytes, truncates
fields and appends a second empty row. Of 280
cases, 153 pass the component contract. Bytewise
delivery and 6,564 packet cuts agree with the
ordinary comparison. The 256-row example uses
1,907 bytes in shortest form and 5,631 in the
wide form.

Replay [QDir](Data/QDir.csv) with `lake exe QDirStudy | cmp - Research/Data/QDir.csv`.

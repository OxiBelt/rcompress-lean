# Gzip and zlib vectors from joint fixed parsing

## Wrappers

[JointVectors](../RCompress/Formats/Deflate/JointVectors.lean) lifts [the selected bit path](DeflateJointWire.md) into
the repository's existing wrapper relations. A gzip member
uses an empty preset and any validated header. Its stored
length adds the header and eight trailer bytes. The zlib
writer uses the exact supplied dictionary or no preset,
adds ten bytes with the dictionary identifier, six without,
and computes the output checksum independently. These
contracts are scoped to the selected fixed block and
the existing header writers. See [RFC 1952 §2.3](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3)
and [RFC 1950 §2.2](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2).

## Reproduction

[FVectorsStudy](../FVectorsStudy.lean) emits vectors to `.lake/joint-fixed-vectors` by
default. Pass one directory argument to choose a fresh
destination. Compare [FVectors](Data/FVectors.csv) with `lake exe FVectorsStudy | cmp - Research/Data/FVectors.csv`. Every row includes
the raw bytes in hexadecimal, original length, preset length,
visit depth, meaningful bits, stored size, issue count, lag
and both wrapper sizes where applicable. Suffixes are
`.bin` for source, `.raw` for DEFLATE, `.zz` for zlib and
either `.dict` for a preset or `.gz` for a gzip member.
A missing gzip member has recorded length zero.

The optional header exercises extra data, name, comment and
header CRC together. The last repeated input has length 259
to allow a literal and a 258-byte match. Its depth-one graph
is deliberately restricted. The [standalone counterexample](DirectMatchWitness.md)
appears as f2 at widths four and eight. All other vector
requests cover their 64-byte effective history.

## Interoperability record

The generation run produced 26 blocks. The independent gzip
1.14 command decoded all 22 members and pigz 2.8 decoded
the 22 bare zlib streams using `-dc` with redirected input.
The four dictionary cases were checked by both Lean readers.
The workflow compares generated data, checks gzip externally
and exercises the Lean packetized reader with one-byte input
on raw streams and two-byte input on all zlib streams.
No reference codec supplies a search algorithm or timing result.

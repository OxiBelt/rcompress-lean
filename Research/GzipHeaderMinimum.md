# The exact live gzip header population

The [dense codebook](GzipHeaderNumbering.md)
would overestimate the minimum if some entries
were unreachable. [CReachModel](../RCompress/Formats/Gzip/CReachModel.lean) closes that gap by
constructing a byte prefix for each code. The
construction handles short fixed-header histories
separately from the phase where four free bytes
can [set the CRC](GzipHeaderCRCState.md). A
pending final checksum byte has a witness ending
after the first byte of that field. Every witness
uses at most 13 bytes. Its completing suffix may
be much longer.

## Lower and upper bounds

Two of these prefixes with the same saved value
must have the same language of exact header
completions. The distinctness theorem for the
numbered states therefore makes the encoding
injective on the witnesses. This gives a bound
against arbitrary fixed-capacity codes, independent
of the scanner representation.

[HeaderMinimum](../RCompress/Formats/Gzip/HeaderMinimum.lean) proves the converse direction. The waiting
states reached by the byte reader coincide with
live prefixes. Freezing such a prefix and reading
an arbitrary continuation from the restored state
agrees with ordinary header parsing and returns
the exact remaining input. Consequently `minimum`
requires and suffices with 566,291,572,919,328 codes.
One fewer fails. A single word still needs 50 bits.

This minimum is for live header recognition with
opaque extra bytes. It excludes output credit,
body state and retained metadata. Completed and
rejected states are handled separately in the
machine. A byte cursor or retained source supplied
to a decoder would alter the information model.

## Checks

[CReachStudy](../CReachStudy.lean) reconstructs 1,823 representative prefixes,
requiring the scanner to wait without leaving
bytes unread. It completes 92 of them and checks
a one-byte truncation and an exact trailing marker.
[CMinStudy](../CMinStudy.lean) exercises all low flag patterns, truncated
headers, invalid checksums and reserved flags. The
15,248 successful, 10,064 truncated and 114,840
other invalid partitions agree with the reference.
Out-of-range integer states are also exercised.

Replay [CReach](Data/CReach.csv) with `lake exe CReachStudy | cmp - Research/Data/CReach.csv` and [CMin](Data/CMin.csv) with `lake exe CMinStudy | cmp - Research/Data/CMin.csv`.

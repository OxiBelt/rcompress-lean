# How much state survives two header checks?

[RFC 1952 section 2.3.1](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1)
specifies the optional FHCRC using the low half of
the finalized header CRC32. Saving only the visible
half looks tempting at a packet boundary. The relevant
question is which future observations must be preserved.

## Two possible endings

[HeaderCRCState](../RCompress/Formats/Gzip/HeaderCRCState.lean) cancels the known contribution of each suffix
and the final complement. The remaining observation
is the low half after advancing the unknown state by
the suffix length in bits. Two advances separated by
k bytes, for k in {0,1,2}, determine exactly the low
16+8k bits after the shorter advance. The suffixes
need not agree on a common prefix. At k = 2 the two
halves reconstruct the full state. The proof reverses
the shorter advance to recover the original register.

Every projection value has a representative preimage.
Factoring both field observations through an n-bit
checkpoint therefore requires n ≥ 16+8k. Conversely
the projection itself separates all distinct pairs
of outcomes. This is an information bound for the
specified observations. A complete parser also needs
control and length information.

A kernel-checked counterexample starts from states
0 and 0x01000000. The fields agree immediately and
after byte 1. Appending a second 1 separates them.
Discarding the high byte on the evidence of the first
two observations alone would be unsound for a reader
with unrestricted future input.

## Reachability and replay

The construction solves for the four MTIME bytes
between a fixed leading header and a prescribed
suffix, then proves the target CRC at a cut in or
immediately after the extra field. It supplies a
valid subfield completion at every remaining length
from zero to 65,535. Construction and inverse scans
use work linear in the supplied byte sequences
with a fixed-size CRC accumulator.

[GCrcStudy](../GCrcStudy.lean) projects 65,536 states sharing their low
half. Zero, one and two extra bytes yield 1, 256
and 65,536 distinct pairs respectively. For 72
prefixes, two different terminated names generate
144 complete empty members. External tools only
check the emitted vectors.

```bash
set -eo pipefail
lake exe GCrcStudy | cmp - Research/Data/GCrc.csv
lake exe GCrcStudy .lake/gcrc | cmp - Research/Data/GCrcVectors.csv
gzip -t .lake/gcrc/*.gz
pigz -t .lake/gcrc/*.gz
```

# Validate reusable DEFLATE pieces across gzip members

The [file inspection model](Inspect.md) obtains checksums
and lengths from token sequences. A join also needs the
original compressed representation. Parsing each member
for its payload and again for the blocks duplicates work.
Calling a whole-list bit decoder on every remaining byte
suffix can also revisit a large portion of the file just
to form its input bits.

## Shared cursor

Call `RCompress.Deflate.Collect.file limit bytes`.
[MemberCursor](../RCompress/Formats/Deflate/MemberCursor.lean)
keeps corresponding tails of the byte and bit lists.
Expand the file to bits once at entry. Drop eight times
the length of each consumed byte header from the bit cursor.
Use the initial bit count as fuel on each block scan.
It suffices on every shorter suffix and does not require
remeasuring the unread input. Run the exact piece and
token [scanner](Splice.md) from phase zero, ending at
the last block. If that consumes n meaningful bits, the
byte cursor advances by ceil(n/8). The bit cursor skips
the ignored bits after the final block. The two residual
lists agree, for arbitrary values of those ignored bits.

[MemberSpan](../RCompress/Formats/Deflate/MemberSpan.lean)
computes the independent checksum pair using the
demand-based evaluator. The member’s token list has
already been produced by the piece scan. Check LZ
validity from **empty** history and enforce remaining
output credit. Retain the exact raw bytes, the compressed
pieces, the full length, CRC, Adler value and maximum
distance. The record need not retain the token list
or expanded message. It does keep stored-block data.

[MemberEdges](../RCompress/Formats/Deflate/MemberEdges.lean)
uses the verified header parser for every optional field
and verifies both trailer fields in little-endian order.
Move both cursors together. [MemberSeries](../RCompress/Formats/Deflate/MemberSeries.lean)
relates entries to the original gzip member and file
relations. [MemberScan](../RCompress/Formats/Deflate/MemberScan.lean)
accumulates records in reverse and restores order once.
The cumulative budget is reduced by the actual length,
including for members whose ISIZE wraps. Empty input is
rejected. There is no fallback on trailing garbage.
The scanner succeeds exactly on the inputs of the
independent `Gzip.decode` under the same cap.

A member has at least ten header bytes and eight trailer
bytes. The [final-block bound](ByteEdit.md) implies at
least two payload bytes. [MemberLower](../RCompress/Cost/MemberLower.lean)
proves the improved fuel bound floor(file length/20)
and its sharpness. The ten-bit fixed empty block yields
a valid 20-byte member. Any positive number can be
concatenated without using output credit.

## Repeated bit-list formation

[MemberRestart](../RCompress/Cost/MemberRestart.lean)
provides an alternative implementation. It begins every
member on both the remaining bytes and a freshly
constructed bit list for those bytes. Its equality to
the shared cursor covers the whole ordered record list
and failures. The extra counter measures only source
bytes passed to these explicit unpack operations.
A byte is charged once each time its bits are produced.
This is independent of memory accesses inside the
decoder and includes bytes belonging to headers and
trailers. It isolates one operation in this reference
design. A byte-reservoir implementation can avoid the
initial whole-list conversion itself.

For M total input bytes in n members and repeated cost
R, [MemberCost](../RCompress/Cost/MemberCost.lean)
establishes

    M + 10n(n−1) ≤ R ≤ nM − 10n(n−1).

The remaining suffix shrinks by at least twenty bytes
per iteration. The first bound charges at least the
minimum sizes of all future members. The second puts
every possible excess byte in the last member.
When M = 20n both yield exactly 10n(n+1), a verified
family with quadratic work. The shared cursor starts
from M bytes once.

The [test data](Data/MemberCases.csv) demonstrate
both dependence on count and sensitivity to order.
With 256 empty members the counts are 5120 and
657920. With one large optional header and 32 small
members the input has 197281 bytes in either order.
The repeated count is 207841 with the large member
first and 6499713 with it last. The repetition model
is especially wasteful for a small component in front
of a large one.

The [reference data](Data/MemberCorpus.csv) use the
GNU gzip payloads at levels one, six and nine in
order for each message. The last two rows assemble
the level-six members in forward and reverse filename
order. Both have 733662 input bytes. Repeated bit
formation costs 4667628 and 4136316 bytes respectively.
Every member entry matched the alternative reader.
Each per-file test also checked the three raw payloads
against the independently extracted files and the
summary against both checksum functions on the
original plaintext.

## Reproduction and handoff

Prepare the [raw and gzip fixtures](Corpus.md)
and run in the project root.

```bash
set -eo pipefail
export LC_ALL=C
lake build MemberStudy
lake exe MemberStudy --oracle | grep '96 exact triples, 578 rejections'
lake exe MemberStudy | cmp - Research/Data/MemberCases.csv
.lake/build/bin/MemberStudy .research-cache/corpus/*.bin | cmp - Research/Data/MemberCorpus.csv
```

The oracle exercises 96 triples with every optional
flag combination and all block types. It rejects
578 corrupt, empty, history-crossing or over-budget
cases. Both alternatives retain substantial in-memory
data. The shared cursor does not bound memory by the
window. The corpus counters do not measure wall-clock
speed and only the explicit bit expansion is covered
by this traffic analysis.

A port can use a byte span and an intra-byte cursor
over shared immutable storage. Validate optional fields
and member checksums before exposing any joined output.
Keep the initial history empty for **each** member.
Collect segment ranges and summary fields on the same
syntax pass and charge the full output length against
the file cap. This design checks the optional metadata,
then discards it. A metadata-preserving archive needs
a separate output contract.

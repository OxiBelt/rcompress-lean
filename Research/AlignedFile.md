# An edit-limited join from gzip to gzip or zlib

Take a valid nonempty gzip file, a per-boundary cap on
empty blocks and a global budget of original **payload**
bytes that may be changed. Replacing wrappers, moving
unmodified slices and adding new bytes are separate
costs. Require each consecutive raw operand to start
at a byte boundary. Preserve the complete last raw
payload, including arbitrary ignored bits.

## Pipeline contract

Run `Allocate.convert level limit blockCap edits input`
in `RCompress.Deflate`, with a positive blockCap.
The output contains an edit script per internal
boundary, the original last field and the resulting
[raw, gzip and zlib bundle](Meld.md).
For multiple queries on the same input use
`Collect.file limit input` once, then
`Allocate.assemble level blockCap edits entries`.
The implementation constructs fresh wrappers and does
not preserve filenames or other optional gzip metadata.

[CloseProof](../RCompress/Formats/Deflate/CloseProof.lean)
composes the verified open segments with the last raw
field. Every filler consumes zero tokens. Each subsequent
payload is independent of the earlier plaintext. In
particular inserting empty blocks cannot change either
checksum or the maximum referenced distance.
The exact bit proof keeps the final ignored bits as read.

[CloseResult](../RCompress/Formats/Deflate/CloseResult.lean)
proves that the conversion succeeds if and only if
the input parses within the output limit and an aligned
solution respecting both caps exists. Success includes
the whole gzip and zlib round trips, the minimum advertised
zlib window for that field and an efficient point on
the [prefix curve](MemberAllocation.md). No compatible
alternative under the same budgets has a smaller raw
output. Adding the last input and either wrapper adds
the same constants to every price.

## Byte savings

With m internal boundaries, the mandatory number of edits
is at least m and at most 2m. [CloseLimits](../RCompress/Cost/CloseLimits.lean)
proves sufficient admission when the actual mandatory
count fits. A single-member file has m = 0 and passes
with zero changes at every positive block cap.

Each opened operand adds at most eleven bytes when
keeping the original terminal padding is required.
If all profitable changes are affordable, the shortest
unconstrained aligned option adds at most five.
Removing the extra member wrappers saves at least
eighteen bytes per boundary. Thus the total savings
relative to the input obey the following lower bounds.

| Condition | Gzip | Zlib |
|---|---:|---:|
| Any admitted budget | 7m | 7m+12 |
| All profitable edits affordable | 13m | 13m+12 |

[CloseEdge](../RCompress/Experiments/CloseEdge.lean)
checks a 48-byte gzip input that requires the full
eleven-byte overhead. Its first member emits seven FF
bytes and ends at phase one. The remaining seven bits
spell a nonfinal dynamic opening with low HLIT bits
all one. One edit and a one-block cap force at least
41 gzip bytes. A verified witness attains that bound.
A second edit permits 34 bytes on the same input.
The [alignment edge](Meld.md) gives the thirteen-byte
saving when the unconstrained minimum is affordable.

## Experiments and reproduction

The [fixtures](Data/CloseCases.csv) include every
ignored-bit pattern followed by a last member with
all six unused bits set. At cap three the two endpoints
use 439 and 484 changes, with gzip outputs of 2833
and 2584 bytes. The eight-case set exercises every
joint edit report. The small oracle checked 288 valid
conversions through both decoders and rejected 352
calls, including bad trailers, truncations, insufficient
credit, invalid cap zero and insufficient edit budgets.

The [corpus data](Data/CloseCorpus.csv) include separate
per-file triple-level and whole-file-order curves.
For the eleven members in forward order, at a block
cap of three, the following is the complete curve.

| Changed source bytes | Newly emitted literal bytes in the descriptors | Gzip | Zlib |
|---:|---:|---:|---:|
| 10 | 54 | 733526 | 733514 |
| 11 | 51 | 733522 | 733510 |
| 12 | 48 | 733518 | 733506 |
| 13 | 45 | 733514 | 733502 |
| 14 | 44 | 733512 | 733500 |
| 15 | 44 | 733511 | 733499 |

The repeated literal count in the final two rows
is possible because the second choice retains one
fewer original byte. In reverse order the corresponding
gzip endpoints are 733527 and 733512. The ordering
is part of each workload. GNU gzip 1.14 and pigz 2.8
verified both wrappers on each of 121 outputs, comprising
72 fixture pairs and 49 corpus pairs.

Prepare the [reference gzip files](Corpus.md), then run

```bash
set -eo pipefail
lake build CloseStudy Pipe
lake exe CloseStudy --oracle | grep '288 complete conversions, 352 rejected calls'
lake exe CloseStudy .lake/closure-vectors | cmp - Research/Data/CloseCases.csv
for f in .lake/closure-vectors/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
  .lake/build/bin/Pipe zlib 4 4096 < "${f%.gz}.zz" | cmp - "${f%-*}.bin"
done
export LC_ALL=C
.lake/build/bin/CloseStudy .research-cache/closed-fixtures | cmp - Research/Data/CloseCases.csv
.lake/build/bin/CloseStudy .research-cache/closed-corpus .research-cache/corpus/*.bin | cmp - Research/Data/CloseCorpus.csv
for f in .research-cache/closed-{fixtures,corpus}/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
  pigz -dc < "${f%.gz}.zz" | cmp - "${f%-*}.bin"
done
```

## Porting constraints

Do not count the terminal member as another opportunity
for edits. A converter must know a subsequent member
exists before clearing the current final flag. Retain
the validated byte slices and descriptors until they
are emitted. The optimum requires global information,
so an online producer irrevocably writing each choice
before the next member arrives would require a different
theorem. The implementation materializes contiguous
output for comparison and wrapper validation. New
literal counts exclude wrapper bytes, validation work,
storage of input pieces, reading source arrays and
writing the final sink. An API accepting immutable
slices can use the [edit descriptors](ByteEdit.md)
directly. No CPU timing follows from the byte counts.

# Incremental Zstandard decoding and the exact expansion envelope

## What the proof covers

For every policy, output limit and list of input packets, the decoder
returns the same option of bytes as the complete Zstandard decoder on
their concatenation. Equivalently, success means exactly that the wire
and output satisfy the independent stream relation and the output fits
the limit. Empty packets, optional fields, dictionaries, skippable
frames, multiple standard frames, both distance profiles and checksum
rejection all occur within the theorem. Earlier
[interpretation and policy qualifications](ZstdDecoder.md) still apply.

* [ZstdDriver](../RCompress/Formats/Zstd/ZstdDriver.lean) has three
  modes. Read a frame opening, wait for a complete block, or compare
  the four-byte checksum. An additional bit at the opening distinguishes
  an empty file from an accepted end of a series. Opening a new frame
  resets its tables, position, checksum and history. Output credit is
  cumulative across frames.
* [StreamStep](../RCompress/Formats/Zstd/StreamStep.lean) and
  [StreamBody](../RCompress/Formats/Zstd/StreamBody.lean) relate each
  event to the block grammar, including rejection, the state for
  replay and the exact suffix. [StreamClose](../RCompress/Formats/Zstd/StreamClose.lean)
  discharges the content-size and checksum obligations.
* [StreamFrame](../RCompress/Formats/Zstd/StreamFrame.lean) proves
  frame composition. [StreamSeries](../RCompress/Formats/Zstd/StreamSeries.lean)
  proves the result for arbitrary cuts. [PullDriver](../RCompress/Core/PullDriver.lean)
  proves that repeated single-event delivery has identical semantics.
  The end-to-end theorem for the pull schedule is
  `RCompress.Zstd.Incremental.drained`.
* The encoding rules are in [RFC 8878 §3.1](https://www.rfc-editor.org/rfc/rfc8878#section-3.1).
  The default HTTP window cap follows
  [RFC 9659 §5.1](https://www.rfc-editor.org/rfc/rfc9659#section-5.1).
  An override selects a different resource policy.

## Memory and release semantics

The decoder retains the current rolling history, entropy tables,
scalar state and partial input. The block executor uses
[three copy sources](ZstdSources.md) and the front end uses the
[event scanners](ByteDriver.md). No complete frame series is required.

| Logical resource | Proved maximum |
| --- | --- |
| One nonempty pull | 131,072 output bytes |
| Suspended raw input bytes in a scanner | 131,071 |
| Rolling history cells | Minimum of the policy cap and the frame output so far |
| Unfinished checksum stripe | 31 bytes |
| Literal book | 256 widths, maximum depth 11 |
| Literal-length, offset and match-length tables | 512, 256 and 512 FSE cells |

[DriverCredit](../RCompress/Cost/DriverCredit.lean) accounts for every
emitted byte. [TrackBounds](../RCompress/Cost/TrackBounds.lean) checks
all four table modes and both dictionary forms.
[Resident](../RCompress/Cost/Resident.lean) propagates an invariant
through all successful packets and pulls.
[StreamStorage](../RCompress/Cost/StreamStorage.lean) bounds suspended
input bytes. The mathematical output prefix used in the proof is absent
from the runtime state.

Table bounds assume the supplied dictionary tracks respect the same
limits. The theorem derives that premise for the built-in empty state
and validated raw or formatted dictionaries. The equivalence theorem
itself quantifies over arbitrary policies. The bounds are logical counts.
The caller's dictionaries, temporary block input and output, entropy
scratch, decoded scalar fields, packet memory, allocation overhead and
representation of large natural numbers are separate. Avoid using the
counts as a peak-heap estimate.

A packet may produce multiple complete blocks. Pulling allows the
consumer to release them individually. A valid partial input can emit
nothing, and a single next byte can release 128 KiB. The current
baseline waits for an entire block before releasing its bytes, even
for uncompressed data. The checksum covers only the generated frame
output. At an enabled checksum the decoder releases the history and
retains the expected low 32 bits until the trailer arrives.

## Tight total-output bound

[ZstdExpansion](../RCompress/Cost/ZstdExpansion.lean) proves that for
an accepted series of length `n` the output is at most

```text
131072 * floor((n-6)/4)
```

A standard frame needs at least six header bytes. Every block with
nonempty output needs three header bytes and at least one data byte.
A compressed block has at least its literal header. Each block outputs
at most 128 KiB. Skippable frames use at least eight bytes and produce
no output. Summing with integer division preserves the upper bound.

[ZstdExtremal](../RCompress/Cost/ZstdExtremal.lean) proves attainment
under the HTTP policy for **every** length at least eight, as well
as impossibility below eight. A length-eight empty skip and a
length-nine empty standard frame cover the zero cases. At longer
lengths use full run-length blocks. One or two extra bytes go into
a zero dictionary identifier field, while three go into an empty
nonfinal raw block. No content length or checksum is needed. The
witness succeeds exactly when the budget covers the maximum.
The proof is independent of any large output materialization.

This is a whole-series bound. Subtracting six from a new packet size
would underallocate on a carried RLE prefix. Use remaining output
credit before expansion, and limit each delivery separately.

## Reproduction and late errors

```sh
lake build Pipe ZstdStreamStudy
p=.lake/build/bin/Pipe
s=.lake/build/bin/ZstdStreamStudy
"$s" --vector good | "$p" zstd 17 131075 > .research-cache/delivered
"$s" --vector source | cmp - .research-cache/delivered
"$s" --max 14 | "$p" zstd 1 262144 | wc -c
"$s" | cmp - Research/Data/ZstdStreamFixture.csv
"$s" .research-cache/corpus/*.bin | cmp - Research/Data/ZstdStream.csv
```

The pipe accepts `zstd` or `zstd-inclusive`, a positive packet size
and the total output limit. Add `window MAX_WINDOW` to change the
cap. Add `raw PATH` or `formatted PATH` to supply one dictionary.
The Lean policy supports an arbitrary dictionary lookup function.
EOF is required for acceptance. **Check the process exit status
before trusting output.** A later error can follow a successful
delivery. Use a transactional sink if the output must be atomic.

At sizes 1, 3, 6, 15, 16, 20, 91 and 65,536, these ten checks per
size gave the following results. The two-block fixture writes
`ABC` and then 131,072 copies of byte seven. Its normal wire
length is 20 bytes.

| Vector and condition | Exit | Provisional bytes |
| --- | ---: | ---: |
| good or known content length | 0 | 131,075 |
| wrong checksum or trailing invalid magic | 9 | 131,075 |
| missing checksum byte | 5 | 131,075 |
| content-length mismatch or budget 131,074 | 9 | 3 |
| truncated final block | 5 | 3 |
| window cap 131,071 | 9 | 0 |
| skip with zero window and output allowance | 0 | 0 |

All twenty extremal fixtures of input sizes 8 through 27 were also
decoded byte-for-byte by Zstandard CLI 1.5.7. The executable tests
cover 6,599 two-cut packet partitions with empty packets, malformed
bytes, truncation, the full pending capacity and maximum pull size.

The [Canterbury](Corpus.md) reference inputs at levels 1, 3, 9 and
19 passed the pipe at sizes 1, 17, 4,096 and 131,072. That is 176
comparisons. The [two dictionary fixtures](ZstdDecoder.md) passed
at all four widths. Eleven two-frame concatenations and 22
[grouped stream](ZstdGroups.md) comparisons under both profiles
also passed. [Per-packet observations](Data/ZstdStream.csv) give
99 additional runs over two external levels and the grouped frames.
The first-release column counts compressed bytes consumed through
the first nonempty block. Peeks at pending input are taken at pull
boundaries, so the observed maximum can depend on the packet size.
[Short fixtures](Data/ZstdStreamFixture.csv) include the large RLE
release and a ten-thousand-byte discarded payload. No timing claims
follow from these observations.

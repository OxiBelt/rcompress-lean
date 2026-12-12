# Handoff · Zstandard frame syntax and plain blocks

## Coverage

The frame relations follow [RFC 8878 §§3.1–3.1.2](https://www.rfc-editor.org/rfc/rfc8878.html).
The HTTP window predicate is a separate profile under
[RFC 9659 §3](https://www.rfc-editor.org/rfc/rfc9659.html). All names
below are in `RCompress.Zstd` unless qualified.

| Interface | Guarantee |
|---|---|
| `header_iff` | Exactly the header field relation, preserving the unread suffix |
| `Block.read_iff` | Block tag, logical size and physical size validated against the window |
| `blocks_iff` | At least one block through the first last-block marker |
| `frame_iff` | Exact frame extent, including an optional checksum field or skippable metadata |
| `series_iff` | Complete syntax of a concatenation, including the empty internal suffix |
| `plain_stream_exact` | Nonempty raw/RLE/skippable series decoded with total output and window limits |
| `plain_roundtrip` | All inputs under sufficient budget and window, including empty input |

`HeaderSpec` admits both settings of the unused descriptor bit, since
a decoder ignores it. The encoding used here sets it to zero. A reserved
bit must be zero. Single-segment frames derive their window from the
declared content size. Otherwise the window descriptor uses an exponent
and mantissa. Two-byte content sizes add 256. Unknown size is distinct
from zero. The decoder can refuse windows above its configured capacity.
`http_window_accept` proves every HTTP-sized window passes that particular
gate when capacity is at least 8,388,608 bytes. `plain_http` proves this
encoder emits a conforming window. These window theorems do not imply
full Zstandard content-coding support.

The syntax parser requires at least three bytes of input per block and
eight per frame. `BlockStream.count` and `Series.count` justify exact
fuel limits. The outer parser can recognize a compressed envelope
without accepting its compressed data. The plain semantic profile
requires no dictionary ID, no checksum and no compressed blocks.
It checks known output sizes and uses the caller's remaining output
credit before expanding a run. Syntax, format validity and resource
admission remain separate.

## Encoding choice

Use a descriptor with a 128 KiB window, absent content size and no
dictionary or checksum. Partition the source at 128 KiB boundaries.
Emit a raw block unless the block is a run longer than one byte. Each
block has a three-byte header. Only the last block sets the final flag.
For empty input emit one final empty raw block.

`select_min` proves minimum serialized size among raw and RLE blocks
with the same source fragment. `chunks_bound` gives at most n plus
three bytes times max(1,⌈n/131072⌉) before the six-byte frame prefix.
No global segmentation optimum follows. The reference recursively
computes list lengths and materializes all input and block descriptors.
A future streaming implementation can count down block credit instead
and delay only the final flag, testing a run while collecting a block.
The reference's storage is not a constant-memory streaming bound.

## Reproduction

Build `lake build Vectors` and use `lake test`. The tests cover all 256
descriptor bytes, 16 skippable magics, truncation, wrong content size,
over-budget runs, reserved blocks, window endpoints and concatenation.

```bash
set -euo pipefail
mkdir -p .research-cache/vectors
head -c 262145 /dev/zero > .research-cache/vectors/twoRuns
.lake/build/bin/Vectors zstd-plain < .research-cache/vectors/twoRuns |
  zstd -qdc | cmp - .research-cache/vectors/twoRuns
printf A | zstd -q --no-check -c |
  .lake/build/bin/Vectors unzstd-plain 1 | od -An -tx1
```

Zstandard CLI 1.5.7 decoded the six Lean frames for empty, one byte,
the greedy trap, repeated hello, ABC × 4 and 262,145 zeros. The last
frame occupied 18 bytes including headers. The Lean reader accepted
reference raw frames for empty, the trap and one byte. The reference
`hello hello hello\n` used a compressed block. Its syntax was accepted
and the plain profile rejected the payload as expected. That fixture
is retained for compressed-decoder testing.

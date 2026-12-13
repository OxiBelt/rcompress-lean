# Fusing DEFLATE input and circular replay

## Streaming interface

[PacketDecoder](../RCompress/Formats/Deflate/PacketDecoder.lean)
combines the [bounded bit machine](DeflateMachine.md) with the
[rolling replay buffer](RollingHistory.md). The entry points in
`RCompress.Deflate.Streaming` are `start`, `feed`, `run`,
`receive` and `decode`. For bounded input calls use the first two.

* Start with a tree policy, advertised window, refill cap and
  engine. Supply the initial history and the output credit. A
  window larger than 32,768 does not extend DEFLATE distances.
* More delivers a provisional output slice and a new port.
  Preserve the port exactly. It contains the numeric bit residue,
  grammar state, history ring and remaining credit.
* Done delivers the last output slice, credit and unused bytes.
  A wrapper can read its trailer from that suffix. A strict raw
  consumer requires an empty suffix and end of input.
* Error identifies an irrecoverable syntax error, an unavailable
  copy source or insufficient output credit. Insufficient input
  can produce More, including for an impossible short prefix whose
  transition bound has not been reached. More at end of input
  is never a successful stream.

The [driver](../Pipe.lean) reads bounded input chunks from standard
input and flushes each nonempty provisional chunk. A nonzero exit
invalidates the whole result. It cannot retract prior writes. The
output cap is cumulative. This is a research interoperability tool.

## Schedule and proof

1. Refill at most eight bytes into the proved 64-bit reservoir,
   respecting pending bits and the caller cap. Run all complete
   syntax transitions. Each consumes positive input. A refill
   produces at most 64 temporary tokens.
2. Replay these tokens into the current output packet. Process
   successfully parsed items even if the subsequent syntax is
   irrecoverable. This gives an earlier copy error precedence over
   a later syntax error. On the same token, check output credit
   before accessing history.
3. At the end of the caller's input span, pack remaining bits and
   retain the necessary suffix of the decoded history using the [ring commit rule](RollingHistory.md). A final packet
   does not need another history commit.

[ReplayBridge](../RCompress/Pipeline/ReplayBridge.lean) proves
compositional execution of the ideal reader and token interpreter,
including the first failure. [FuseDrive](../RCompress/Pipeline/FuseDrive.lean)
equates the bounded loop to that ideal execution. [Transport](../RCompress/Pipeline/Transport.lean)
proves the effect of releasing output and resetting the staging
array. [Port](../RCompress/Pipeline/Port.lean) and
[WirePackets](../RCompress/Pipeline/WirePackets.lean) prove exact
observable composition across all finite chunk schedules. These
include empty chunks and changes of refill cap and engine. The
observed ring is its chronological contents. Its physical cursor
can differ across partitions. Converting the reply to an optional
output and suffix gives exactly the old grammar's reader for any
window, history and budget.

[PortBounds](../RCompress/Cost/PortBounds.lean) preserves the grammar
invariant and the credit equation. A live port holds at most 56
unconsumed bits and at most 32 KiB of history, alongside the bounded
tree and header state described in the machine study. The implementation
uses Lean arrays, lists and natural numbers. These are bounds on
logical fields. They are not claims about resident memory. Whole-input
helpers can retain all their returned data.

## Sharp output bound across arbitrary packet cuts

A crude bound of 8 × 258 bytes per input octet follows just from
positive token width. It loses a factor of two. A copy needs at
least one bit each for length and distance. A subtle case occurs
when a preexisting partial token finishes using only one new bit.
With seven remaining bits it might appear possible to encode three
two-bit copies and one more literal.

[ShortCodes](../RCompress/Cost/ShortCodes.lean) rules this out.
If a copy is only two bits, the length symbol has a one-bit code.
Another one-bit literal would exhaust both possible prefixes, leaving
no code for the mandatory end marker. The proof uses determinism of
alphabet parsing with arbitrary following bits. It applies to both
tree policies, including incomplete prefix trees.

For a fresh transition boundary with b bits, define

```text
F(b) = 258 floor(b/2) + (b mod 2).
```

[Inflation](../RCompress/Cost/Inflation.lean) proves by induction on
reader progress that total token output is at most F(b). Two stronger
facts are carried simultaneously. With a one-bit literal and b ≥ 2
the inequality is strict. Without one, output is at most
258 floor(b/2). It follows that for **all** states satisfying the
control invariant and b ≥ 2, the second bound holds. Zero or one
bit permits at most one byte.

At a waiting cursor the first new action must consume at least one
new bit. Reserve 258 bytes for it. The next action starts at a fresh
transition boundary with at most 8n−1 bits for n new octets. At
most 4n−1 further full copies fit. The small remainder cases satisfy
the same bound for n ≥ 1. No bytes are emitted on an empty call.
[PacketCap](../RCompress/Cost/PacketCap.lean) proves the following
bound for both More and Done, including arbitrary preset and partial
input states.

```text
output bytes ≤ min(remaining credit, 1,032 × compressed bytes supplied)
```

This includes a call that also returns an unread suffix. A caller
using machine integers should avoid overflow in the product by
checking the credit threshold before multiplication.

## Attainment

[FourCopies](../RCompress/Experiments/FourCopies.lean) constructs
a nonfinal fixed block emitting one byte 65, then a final dynamic
block with one-bit end and length-258 symbols and a one-bit distance
one. The first block occupies 18 bits. The second opening and
description occupy 358, giving a 47-byte preamble. A byte 0x55
then represents four length-258 distance-one copies. A final zero
byte carries the end marker and padding.

[Suspend](../RCompress/Formats/Deflate/Suspend.lean) proves the
effect of fragments ending on transition boundaries independently
of their suffix. [ReachPeak](../RCompress/Experiments/ReachPeak.lean)
proves the exact preamble checkpoint is reached, all n repetitions
emit 1,032n bytes in one packet and the next byte finishes the
stream. One byte less credit gives the output-limit error for every
positive n. The complete raw stream also has an accepted expansion
of 1+1,032n bytes in the original reader. This is a packet bound.
Headers and alignment still count toward the complete compressed size.

## Experiments

[WireStudy](../WireStudy.lean) checks actual data and the saved state
on each call. The [Canterbury table](Data/Wire.csv) uses level-six
GNU gzip raw payloads. The [synthetic table](Data/WireSynthetic.csv)
uses the rate witnesses and both maximum dynamic descriptions.
Each input's frontier minimizes calls, bytes supplied before first
nonempty release, peak output per call and logical ring writes.
These exclude initialization and any history no longer needed on
a successful terminal call. An empty stream has first-release value
zero. First-release position describes a caller's packet boundaries,
not a time measurement.

| Input bytes per call | Calls | Empty outputs | Largest output | Max saved bits | Ring writes |
|---:|---:|---:|---:|---:|---:|
| 64 | 11,466 | 26 | 35,250 | 33 | 2,774,498 |
| 512 | 1,439 | 0 | 54,149 | 26 | 2,744,996 |
| 4,096 | 184 | 0 | 79,938 | 23 | 2,534,415 |
| 16,384 | 50 | 0 | 199,976 | 16 | 1,277,952 |

All four schedules are efficient within this set on every corpus
member. None is an unconditional choice. With 64 repeated 0x55
bytes, a 16-byte input packet attains 16,512 output bytes. The
observed corpus maxima are much smaller than permitted by the proof.

## Reproduce and transfer

Use the [corpus protocol](Corpus.md) and [partition controls](BlockCuts.md).
The following commands exercise the stdin driver.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe WireStudy | cmp - Research/Data/WireSynthetic.csv
lake exe WireStudy .research-cache/corpus/*.bin | cmp - Research/Data/Wire.csv
cd .research-cache
p=../.lake/build/bin/Pipe
v=../.lake/build/bin/Vectors
for f in corpus/*.bin; do
  for level in 1 6 9; do
    for chunk in 31 4096; do
      "$p" deflate "$chunk" 8 1100000 < "$f.$level.raw" | cmp - "$f"
    done
  done
  "$p" deflate 257 4 1100000 < "$f.strict.blocks" | cmp - "$f"
done
for n in 0 1 2 17 64; do
  budget=$((1+1032*n))
  "$v" peak-packet "$n" </dev/null > "pulse$n.raw"
  "$p" deflate 1 8 "$budget" < "pulse$n.raw" > "pulse$n.txt"
  head -c "$budget" /dev/zero | tr '\000' A | cmp - "pulse$n.txt"
  gzip -nc < "pulse$n.txt" > "pulse$n.gz"
  { head -c 10 "pulse$n.gz"; cat "pulse$n.raw"; tail -c 8 "pulse$n.gz"; } > "pulse$n.test.gz"
  gzip -dc < "pulse$n.test.gz" | cmp - "pulse$n.txt"
  pigz -dc < "pulse$n.test.gz" | cmp - "pulse$n.txt"
done
```

All 77 corpus comparisons and ten external wrapper checks passed.
[Tests](../Checks/WireReplay.lean) check 3,702 three-part deliveries,
error precedence, maximum rates and window limits. The driver uses
exit 1 for command errors, 2 for definite syntax failure, 3 for
history, 4 for credit, 5 for an incomplete or undecided prefix at
EOF and 6 for trailing data.

For a future implementation, commit before transferring ownership,
do not silently discard bytes prefetched past the end and document
whether earlier output is provisional. The packet bound assumes
complete copy replay. A smaller output buffer needs backpressure
and a continuation for a partially issued token. Stopping midway
through a copy without that continuation changes the stream semantics.

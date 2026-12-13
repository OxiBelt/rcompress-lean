# Capping unfinished Brotli productions

The `literal Q` path of `Pipe br` and `Pipe br-shared` now calls
`Micro.Capped.poll`. The output quota Q must be positive. The
caller chooses a total output limit K. Keep treating output as
provisional until successful EOF. A malformed input may now fail
before the next read or before the final provisional write.

## What can be discarded?

Failure of an atomic read alone does not distinguish truncation
from invalid input. [The header ceilings](BrotliHeaderLimit.md)
bound the size of a successful read. If the same production
already failed on at least that many bits, every possible future
also fails. This is a sufficient rejection rule. Short malformed
prefixes can still survive until the next read or EOF.

The proof must handle several kinds of pause. For example, bounding
a whole insertion by its command tag would reject valid streams.
The [interruptible decoder](BrotliLiterals.md) enters an insertion
as soon as it can read a positive length fitting the meta-block.
A paused outer command cannot have passed this test. This shrinks
the proof obligation to a missing tag or a command with no
literals, followed by a single reference.

The following are inclusive limits on retained **bits**, after
clipping raw data and metadata and before attaching another
packet. Extended mode permits an ordinary window. Use the actual
selected distance parameters in the body.

| Cursor | Ordinary | Extended |
|---|---:|---:|
| Window field at stream start | 6 | 13 |
| Meta-block header | 30 | 30 |
| Raw bytes or metadata | 0 | 0 |
| Whole coding header | 2,219,073 | 2,905,153 |
| Positive body budget outside an insertion | 185 | 222 |
| Next inserted literal | 68 | 68 |
| Reference after the insertion | 92 | 129 |
| End padding | 7 | 7 |

The coding-header rows are sharp for the whole-production
reference decoder. Other rows are safe ceilings. Some phases
are unreachable as valid pauses at byte boundaries. A paused
body with zero output still due has no successful continuation.
Its close and coverage checks consume no bits.

## Derivation and code map

All declarations below are in `RCompress.Brotli`.

- `Limit.opening` and `Limit.outer` account for the reserved bit,
  extended WBITS, padding-independent header fields, metadata and
  the final-block flag. `Limit.withCap` supplies initial table
  properties. `Limit.switched` bounds a type switch at 54 bits
  (two symbols of width at most 15 and at most 24 extra bits).
- `Limit.commandBits` bounds the command at 117, reduced to 93
  when the insert length is zero. The exact inverse of the insert
  band consumes no extra bits for zero. `Limit.literalBits`
  gives 54 + 15. `Limit.extraLimit` reduces 62 to 61 for an
  extended distance by checking the maximum value of the whole
  group. A distance symbol plus its extras costs at most 93 or
  130 bits including the switch. `Limit.planRead` propagates
  category bounds. `Limit.blocked` combines the two outer cases.
- `Limit.awaited` takes a hypothetical success after more input
  and extracts a strict extension of the first step. This uses
  the same bit phase and K, even if the prior pause resulted from
  a failed demand check. `Micro.noMore` transfers the argument
  to rolling state, including the literal and reference readers.
- `Micro.drivesReady`, `readyClip`, `readyPoll` and `readyDrain`
  preserve or establish these hypotheses along actual transitions.
  `Micro.Capped.collect_eq` proves the guarded IO schedule's pure
  collector equals a filter on the old result. `filtered` proves
  any deleted cursor would give failure on **all** continuations.
  `packetized` maintains the invariant for arbitrary lists of
  packets including empty ones. `exact` gives equality with
  `Brotli.decode`, including invalid wires and output limits.
- `Micro.Capped.retain` and `space` bound stored suffixes and the
  next joined input by 2,905,153 and 2,905,153 + 8N bits for N
  new bytes. `envelopeOK` yields the smaller nonheader bound.
  `parked` and `next` preserve the previous ready-array guarantees.

This counts logical input bits. A Lean list node is larger than
one bit. A packed queue of 363,145 bytes holds the global suffix
if repacked from bit zero. Charge any separate byte-alignment
slack, codebooks, dictionary, growing history, output buffers,
input ownership and temporary construction separately. A direct
implementation keeps an unread length so the guard is O(1).
This model traverses the final suffix once per pause to count
bits. A whole header can still be reparsed for each refill.
This bound alone does not establish low latency.

## A byte cut one bit before completion

`Limit.Peak.Offset` selects a nonfinal singleton block that
outputs 66 zeros in ordinary mode and 130 in extended mode.
Five and six extra insert bits put the end of the following
maximum coding header at bit 1 of a new byte. The two prefixes
before the coding header have lengths 95 and 111 bits.
The second block adds 50,640 zeros and exercises the large
tables. `valid` proves both complete streams. `size`, `whole`
and `split` prove the exact cut and its extendibility.
`reachesCut` proves that the reference pump reaches the
specified partial coding header at this byte boundary.

[The recorded run](Data/BrotliInput.csv) also checks the actual
guarded rolling cursor, the already delivered output, resumption
at quota 17, surplus input and controls replacing the coding
header with an overlong run of ones. The prior unguarded machine
kept these invalid suffixes. Brotli CLI 1.2.0 decoded the
ordinary witness and rejected the extended witness, consistent
with the [distance-profile qualification](BrotliHeaderLimit.md).
The reference implementation does not serve as the specification.

The short oracle compares all two-byte strings in both window
modes at K = 4. One packet at quota 2 and two at quota 1 agree
with the decoder. There are 99 final successes, 34,532 early
failures and 96,540 retained cursors including the successes.
All 512 one-byte prefixes are checked too. Repeating the
[prior corpus checks](BrotliLiterals.md) through the updated
`Pipe` passed all 44 full streams, 44 small streams, 11 raw
dictionary prefixes and 18 dictionary controls and crossings.

```bash
set -euo pipefail
lake build InputStudy Pipe
lake exe InputStudy --oracle | grep '99 accepted, 34532 early failures'
lake exe InputStudy --cuts .lake/offsets | cmp - Research/Data/BrotliInput.csv
p=.lake/build/bin/Pipe
for key in small large
do
  if test "$key" = small
  then mode=br width=277396
  else mode=br-shared width=363158
  fi
  base=".lake/offsets/$key-cut"
  "$p" "$mode" "$width" 50770 literal 17 < "$base.br" | cmp - "$base.bin"
  if "$p" "$mode" 400000 50770 literal 17 < "$base.bad" > .lake/bad-coding
  then exit 1
  else test "$?" -eq 9
  fi
done
brotli -dc .lake/offsets/small-cut.br | cmp - .lake/offsets/small-cut.bin
```

## Implementation handoff

Keep the guard at an exhausted pull after alignment and raw
clipping. Never apply it to a full input packet before parsing
or to the suffix accompanying an intermediate output delivery.
Neither point has a failed read certificate. Preserve the
positive-insertion fast path and make the distance status depend
on both the remaining literals and the copy budget. Failing a
guard terminates the frame. It cannot skip data or resynchronize.
Keep the window flags distinct. The narrow width profile is a
separate experiment. The shifted maxima rule out reducing the
global whole-header threshold without more parser state.

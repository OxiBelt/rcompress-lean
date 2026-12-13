# Interruptible Brotli insertions

The [quota decoder](BrotliQuota.md) controls the size of writes
but can construct an entire literal insertion before returning.
This experiment places checkpoints inside the command itself.
It proves an output staging limit tied to the caller's quota.

## Command decomposition

Start in an ordinary rolling checkpoint. If the current command
requests a positive number of literals within the reserved
meta-block output, read its tag and extra bits exactly once in the
split path. Remember the following data.

* Coding tables, environment and the last-block flag.
* Command copy parameters and the category state after the tag.
* Remaining literal count and post-insertion block budget. Keep
  these separate. The latter is fixed throughout an insertion.
* The bank with recent distances and access to the last two bytes.
  Literal and distance categories are advanced independently.

Read the next type change if necessary, select the literal context
from the current last two bytes and read one symbol. Push the byte,
advance that category and decrement the literal count. At an input
pause keep exactly the current position in this procedure. At the
output quota release the pending array, commit its suffix to the
growing ring and continue. No reverse list of the full insertion
is needed.

When the count reaches zero the post-insertion budget decides
whether there is a reference at all. If that budget is zero, go
directly to block termination. Otherwise read the explicit or
implicit distance using the original command parameters and the
updated contexts. A partial distance can pause here. Validate the
copy and use the same immediate or deferred delivery gates as the
quota solver. An in-range context lookup can still fail if data are
malformed. Invalid completed references cannot be repaired by
a later suffix.

Zero-insertion commands retain the old progress gate. A transformed
word can have length zero. A branch that has already emitted literals
can complete with such a reference without requiring that the
reference itself make progress. Imposing the original whole-command
gate again at the end of that branch would exclude valid paths.

## Proof structure

[LiteralStep](../RCompress/Spec/LiteralStep.lean) separates one byte
from the original grammar, including the previous-byte carry.
[InsertionTail](../RCompress/Spec/InsertionTail.lean) defines the
unread part as a continuation.
[FirstLiteral](../RCompress/Spec/FirstLiteral.lean) proves equivalence
after the command header. [LiteralCredit](../RCompress/Spec/LiteralCredit.lean)
proves the complete command's demand and positive progress.
[LiteralPause](../RCompress/Spec/LiteralPause.lean) and
[LiteralReference](../RCompress/Spec/LiteralReference.lean) preserve
the EOF observation for every future suffix. A failed read at a
checkpoint differs from a completed but invalid reference.

[MicroPhase](../RCompress/Spec/MicroPhase.lean) uses a rolling
bank related to the earlier full output. Decrease lexicographically

    (limit − committed bytes + unread bits, phase, rank).

The outer parser has phase one. A tail with positive remaining
literal count has phase zero. A tail with no remaining literals has
phase two. A tag that consumes no bits may still enter a positive
insertion. Each literal spends credit even when its code is a
singleton. A zero-length transformed word can then return to the
outer stage from phase two. The old category rank handles unchanged
outer stages.

[Signal semantics](../RCompress/Pipeline/MicroSignal.lean) distinguish
pause, failure, internal continuation and delivery. See
[byte reads](../RCompress/Pipeline/MicroByte.lean), [reference completion](../RCompress/Pipeline/MicroReference.lean),
[unchanged outer transitions](../RCompress/Pipeline/MicroOuter.lean)
and [raw cuts](../RCompress/Pipeline/MicroRaw.lean).
The raw path consumes at most the available output space and the
number of complete wire bytes. It can leave a zero-count payload
to advance at the next step. A pause still enforces alignment.

[Entry](../RCompress/Pipeline/MicroEntry.lean) and [drive](../RCompress/Pipeline/MicroDrive.lean)
prove progress up to an observable event. [Parking](../RCompress/Pipeline/MicroIdle.lean)
applies the earlier alignment and raw-data normalization.
[Collection](../RCompress/Pipeline/MicroPacket.lean) and
[stream equivalence](../RCompress/Pipeline/MicroStream.lean) prove
the same optional output as whole-word decoding under any positive
quota, input partition, budget, window profile and source environment.
The [driver interface](../RCompress/Pipeline/MicroInterface.lean)
also proves equality of one poll with the materializer and strict
descent at each intermediate delivery. As before, IO itself is
external to the pure proofs.

## Precisely which buffer is bounded?

Let q be positive. Initially the ready output array is empty.
Each poll that delivers a bundle exposes a first array of at most
q bytes, followed by an optional deferred effect. It returns to an
empty array after the delivery. A parked cursor has strictly fewer
than q ready bytes, including after alignment normalization. The
property is preserved by draining and starting the next packet.
See [ReadyArray](../RCompress/Cost/ReadyArray.lean),
[ReadyBody](../RCompress/Cost/ReadyBody.lean),
[ReadyOther](../RCompress/Cost/ReadyOther.lean) and
[ReadyClip](../RCompress/Cost/ReadyClip.lean). The previous
[bounded-piece theorem](../RCompress/Pipeline/OutputBundle.lean)
still limits each write, including those that straddle the two
parts of a bundle.

The theorem concerns ready data. It excludes compressed input,
materialized dictionaries and tables, transformed words, the ring
and any temporary repair arrays. Header productions can still be
retried. In particular this layer alone does not place a fixed cap
on the unread suffix of malformed input. Testing a command header
then delegating zero insertion to the earlier path can duplicate a
read. One-at-a-time literal decoding can be expensive, and the
current stored-data path can count the remaining bit list multiple
times for tiny quotas. Keep those costs in a future comparison.

## Experiments

[LiteralPulls.csv](Data/LiteralPulls.csv) uses the same 44 reference
streams, 4,096-byte input and per-stream axes as the prior
[quota study](BrotliQuota.md). Each output slice and the occupancy
after each input call are checked. All 132 rows survive within
the split strategy, with ties kept. A smaller ready array or
fewer writes can still require more parser activity.

| Quota | Prior writes | Split writes | Prior peak array | Split peak array |
| ---: | ---: | ---: | ---: | ---: |
| 256 | 79,541 | 77,325 | 357 | 256 |
| 4,096 | 5,209 | 5,036 | 4,123 | 4,096 |
| 65,536 | 698 | 696 | 65,536 | 65,536 |

At q = 256 the number of writes fell in 42 streams but rose from
30 to 31 on xargs.1 at quality 6. At q = 4,096 cp.html quality
zero reached 4,095 ready bytes, up from 4,093. At q = 65,536
five streams grew by one or two ready bytes. Earlier release shifts
subsequent cut positions. There is no per-file monotonicity theorem.

[LiteralPullSamples.csv](Data/LiteralPullSamples.csv) includes the
12-byte singleton insertion of length 65,536. At q = 64 the prior
ready array held the entire 65,536 bytes and the split implementation
held 64. With a stored payload of the same length and input width
4,096, the peak fell from 4,096 to 64. This changes storage and
release conditions. It does not eliminate the work of producing the
bytes. Both the Lean driver and Brotli CLI 1.2.0 recovered seven
singleton streams up to 16,777,216 output bytes from 13 compressed
bytes. No native timing claim is made.

The small suite also compared 3,930 partition cases and 9,567
mutation and budget cases against independent decoding. Full-file
driver checks at quota 4,096 recovered all 44 streams. At quota 17
all 55 prefix cases and 18 dictionary crossing and control cases
passed, including single-input-byte delivery for the prefixes.

## Driver and replay

`Pipe br SIZE LIMIT literal QUOTA` and
`Pipe br-shared SIZE LIMIT literal QUOTA [raw|serialized PATH]`
select this execution mode. Output remains provisional until
successful EOF. Do not request the same continuation twice or feed
new input during delivery. Finish the current bundle, call its
continuation once and poll again until parked.

Prepare the [corpus](Corpus.md) and run from the root. The
[rolling dictionary checks](BrotliRolling.md#replay) can also be
run with `literal 17` after each output limit.

```bash
set -euo pipefail
export LC_ALL=C
lake build Pipe QuotaStudy RawStudy
s=.lake/build/bin/QuotaStudy
p=.lake/build/bin/Pipe
.lake/build/bin/RawStudy --oracle
$s --literal-samples | cmp - Research/Data/LiteralPullSamples.csv
$s --single .lake/long-literals
for f in .lake/long-literals/*.br
do
  $p br 1 16777216 literal 4096 < "$f" | cmp - "${f%.br}.bin"
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $s --literal "$f" > .lake/part.csv
    if [ "$first" = yes ]; then head -1 .lake/part.csv; first=no; fi
    tail -n+2 .lake/part.csv
    for quality in 0 4 6 11
    do
      $p br 4096 1100000 literal 4096 < "$f.$quality.br" | cmp - "$f"
    done
  done
} | cmp - Research/Data/LiteralPulls.csv
```

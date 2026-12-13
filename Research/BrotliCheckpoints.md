# Switching from a whole attempt to a continuation

Use `Pipe br N K staged Q W` or `Pipe br-shared N K staged Q W`
with positive input packet size N, total output allowance K,
positive write quota Q and atomic read budget W ≥ 24 bits.
Shared mode accepts the existing `raw PATH` or
`serialized PATH` suffix. The pure API is
`Brotli.Micro.Split.run ctx src ext K W Q parts`.
All declarations below are in `RCompress.Brotli.Micro.Split`.

## Algorithm

1. Start in plain mode. Use the [guarded decoder](BrotliInput.md)
   to process a packet, following deliveries until it parks.
   A coding header wholly available to this reader completes
   without creating a staged parser.
2. At a pause emit and drain the ready output. Keep the plain
   cursor unless the decoder is waiting on the coding header
   of a compressed meta-block. In that case give the pending
   bits once to the [selected script](BrotliFields.md). A
   permanent failure ends the stream. A partial read stores
   the decoder environment, rolling bank, block length, last
   flag, residual script and unread field bits. The earlier
   bit prefix survives only in the proof.
3. For the next packet in staged mode, continue that script.
   Another pause stores the new continuation. On completion
   hand the exact unread suffix to the command body.
   Reuse the already checked output demand. A subsequent
   block can start and finish within this same packet.
4. A paused script at EOF fails. Continue to treat all emitted
   bytes as provisional until the process exits successfully.
   The proof models a reliable sink and packet list. OS errors
   and the effects of the CLI itself are outside Lean's pure
   decoder equivalence.

## Correctness and bounds

`HeaderTransition` proves the reference pump either stays on
the pending coding production or takes precisely the decoded
tables into the body. In particular `silence` proves a settled
coding stage with sufficient prior credit has no complete read.
An invalid field can look incomplete. Only a permanent failure
licenses an early rejection.

`HeaderPause` maintains equality for **every** continuation.
`routeOK` reestablishes the table and category invariants and
`retryOK` justifies resetting the diagnostic counters at each
call. `convertOK` removes the original pending bit list.
`HeaderPacket.exact` (declaration `Split.exact`) equates
the final result to `Brotli.decode` under every list of byte
packets. This includes failures, surplus bytes and empty packets.
Use `validPacket` for one transition and `extend` for a prefix.

| Quantity | Bound or rule |
|---|---|
| Stored bits in a staged coding header | W − 1 |
| Stored bits in all other stages | 222 |
| Next joined input for N new bytes | max(222,W − 1) + 8N bits |
| Ready output at a stable pause | fewer than Q bytes |
| Materialized head of an intermediate delivery | at most Q bytes |
| Total re-submitted input at the reader switches | at most eight times the stream length in bytes |

`bounded`, `dispatchFit`, `releaseFit` and `output` link the
first five rows to the packet machinery. The last two output
bounds retain the [deferred source contract](BrotliQuota.md).
A source descriptor can describe a much longer logical copy.
The input figures exclude the decoded semantic state such as
the partial tree, context map runs, tables and history. W does
not cap every command-body read.

For the final row, assign credit equal to the unread bit length
of a **plain** cursor, zero in staged or failed mode.
`resumes` proves that successful resumption leaves a suffix
strictly shorter than the new input. Otherwise the earlier prefix
would already have supplied the entire production. `kept` proves
that any successful pull leaves a suffix of its input.
When a pull parks on a coding header, charge all its pending bits
to the switch and reset the credit. For a failed whole pull,
conservatively charge all its offered bits. Every packet satisfies

    charge + next credit ≤ old credit + 8 × packet bytes.

`account` telescopes this inequality and `once` specializes
it to a fresh stream. This counts bits offered at the handoff.
It does not pay for grammar-internal work or subsequent field
retries.

`ScanCharge` and `ScanBudget` account for those **staged**
dispatches separately. A new script receives the selected bill
once. A successful elementary read spends one credit. A
resumed script starts with the remainder. A scan that finishes
cannot have incurred a miss. Charge one extra attempt for a
packet ending in a staged pause, or conservatively for a
failed state. `callsBound` proves the aggregate inequality even
if malformed input is followed by more packets. The theoretical
counter `sum` is an accounting evaluator. The IO path does not
perform its duplicate probes.

## Evidence

[Shifted maxima](Data/CheckpointCuts.csv) verify every delivered
slice, ring delivery position, input bound and budget. A
one-byte packetization of the extended stream produced 363,151
coding pauses, at most 23 saved header bits and seven bits
submitted for a second read across two handoffs. The cut one
bit before the last header bit instead charged 2,905,153 bits
for a second read. At W = 24 the resulting cursor still needed
only four unread bits. With all bytes available at once, both
profiles required zero staged calls. The late-cut case rules
out treating a failed whole attempt as free.

The [44 full reference streams](Data/Checkpoints.csv) ran at N = 1
and N = 4,096 with W = 24 and Q = 4,096. Two separate collectors,
one accumulating all output and one checking each slice, agreed
on the original 17 columns. The last two columns instrument
dispatches. All sources were recovered byte-for-byte.

| N | Header pauses | Switches | Re-submitted bits | Max saved bits | Max header bits | Staged calls |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 24,067 | 51 | 122 | 51 | 21 | 78,584 |
| 4,096 | 1 | 1 | 32,740 | 34 | 3 | 10,033 |

[Frontiers](Data/CheckpointFrontiers.csv) group by source,
quality, extension flag and output quota. Minimize packet count,
first-output packet endpoint in bytes, peak and aggregate input,
maximum pending bits and actual staged calls. The aggregate
charges wire bits, the sum of saved suffixes and re-submitted
bits. It conservatively includes any end padding retained at
EOF. The peak uses min(total bits, 8N + observed peak suffix)
for valid streams. A read call to the whole decoder has
unpriced internal cost. The table does not rank native throughput.

## Replay and handoff

```bash
set -euo pipefail
lake build Pipe CheckpointStudy InputStudy
lake exe InputStudy --cuts .lake/offsets
lake exe CheckpointStudy --oracle
lake exe CheckpointStudy --profiles | cmp - Research/Data/CheckpointCuts.csv
.lake/build/bin/Pipe br-shared 1 50770 staged 17 24 \
  < .lake/offsets/large-cut.br | cmp - .lake/offsets/large-cut.bin
lake exe CheckpointStudy --rank Research/Data/CheckpointCuts.csv Research/Data/Checkpoints.csv | cmp - Research/Data/CheckpointFrontiers.csv
```

The oracle checks 131,072 tiny splits and 768 further split
and budget cases including mutations, truncations and trailing
bytes. Rebuild the [corpus](Corpus.md) with the same quality
levels. From its directory run the following.

```bash
set -euo pipefail
export LC_ALL=C
{
  first=yes
  for f in *.bin
  do
    ../../.lake/build/bin/CheckpointStudy "$f" > ../one-checkpoint.csv
    if [ "$first" = yes ]; then head -1 ../one-checkpoint.csv; first=no; fi
    tail -n+2 ../one-checkpoint.csv
  done
} | cmp - ../../Research/Data/Checkpoints.csv
for f in *.bin.*.br
do
  ../../.lake/build/bin/Pipe br 1 1100000 staged 4096 24 < "$f" | cmp - "${f%.*.br}"
done
```

The additional [literal test population](BrotliLiterals.md)
passed with `staged 17 1432` replacing `literal 17`, including
the 44 short corpus streams, 11 dictionary prefixes and 18
control or crossing vectors. The workflow also tests serialized
dictionaries, malformed headers, both shifted streams and an
invalid field limit of 23.

For an independent port, enter staged mode only after a park.
Separate output sink state from the parser. The whole-attempt
input slice can be released after conversion. Avoid storing a
closure that captures that slice. A compact explicit program
counter plus the partial semantic objects suffices. Restore a
body only after the final active-range checks and pass its
unconsumed suffix without byte rounding. Keep any error policy
at the caller boundary. A permanent header error never authorizes
restarting from a different bit position.

# Handoff · Resumable Brotli and output availability

The [stream grammar](BrotliStreams.md) accepts complete words. A decoder
used across [Shared Brotli continuation chunks](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2)
also needs to know whether an output prefix was available at a specific
input cut. Splitting an eventual output solely by declared sizes does
not establish that property.

## Machine

The implementation and relations are in `RCompress.Brotli.Resume`.
`Stage` distinguishes the initial window, meta-block header, payload,
command loop and terminal state. Store unread bits and the stage together
in a `Cursor`. A terminal cursor still needs final zero-fill validation.
A pause can mean incomplete input, invalid input, a silent self-loop or
insufficient output credit. No success is reported until finalization.
Reuse the same output cap across the whole uninterrupted stream.

| Step | Persistent state and checks |
|---|---|
| Window | Choose ordinary or extended grammar from the caller, then retain the actual window, contexts and dictionary sources. |
| Header | Reserve the full MLEN against the absolute stream cap. Empty and skipped blocks reserve no output. |
| Payload | Check alignment and raw data, or parse the full coding header once it is available. Keep a partial production at its starting checkpoint. |
| Command | Preserve three block categories, remaining output, prefix books, recent offsets and byte history. Validate insertion and copy before advancing. |
| End of block | Check coverage. Resume the header grammar or enter the final-fill stage. |

For alignment-sensitive fields only, the remaining bits determine
the alignment since every delivery ends at a byte boundary. `read_eq`
proves the equivalence to absolute bit position. Other command steps
need no absolute cursor-width computation.

`Step` and `Run` are finite derivations over consumed words.
`Run.sound`, `Future.complete` and `stream_iff` prove equivalence with
the earlier independent window, body and sequence relations.
`readAt_iff` and `read_iff` specify each executable transition with
exact residual input. `Step.demand` and `Run.bound` justify charging
a declared block before entering its payload.

`pump` takes every available progress-making step. `Step.stuck` proves
that a silent step with unchanged output and nondecreasing rank is a
self-loop. Such loops can be erased from a successful finite run.
`pump_path` certifies all committed transitions. `Run.finished`
proves the converse even for derivations containing redundant loops.

`Cursor.feed_append` states equality of the **entire cursor** for a
concatenation and for deliveries in sequence. `Cursor.splits` extends
it to lists, and `interrupted` proves final equality with the ordinary
decoder for arbitrary partitions, inputs, extension flags and budgets.
The result includes malformed inputs and surplus bytes. No whole-input
decode-and-compare check occurs in the streaming implementation.

## Output at an interruption

Committed output is always available, including overlap copies that
might extend beyond a caller's current request. Two pending cases
can already expose bytes.

* In a stored block the alignment and the requested number of raw
  bytes must be present. Waiting for the entire block would introduce
  artificial latency.
* In a compressed body, the command and its length bits must have
  arrived. Check the full insertion length against the block. Decode
  the requested number of consecutive literals from the saved initial
  context. A not-yet-readable distance cannot justify any copy bytes.

`Early` specifies these prefixes independently of `peek`. The checkpoint
is retained and these few fields may have to be reparsed.
`Cursor.available_iff` proves the exact executable test against
`Offered`. `compatible` proves agreement of two different-length
literal requests starting from the same contexts.
`Early.stable` and `Cursor.Offered.agrees` prove that **every**
successful continuation starts with the offered bytes. This is a
conditional guarantee. Eventual validation still has to succeed.
Overproduction can stay buffered for the next consumer. Output at a
boundary is charged to its declared resource partition.

## Commit scheduling

A naive speculative advance passes the history array to a writer and
also retains the old checkpoint for rollback. Shared ownership can
force a full copy on each append. `prepare` computes the reference
class, transformed bytes and exact delta from sizes and the already
parsed instruction. `Effect.commit` receives the history only after
all gates pass. `refine_issue` and `commit_size` justify the split.
`advance_eq`, `execute_eq` and `fastFeed_eq` prove exact checkpoint
equality, including when the attempted command is rejected.
Inspection of generated Lean code with the pinned compiler showed the
previous stage being released before invoking the commit path.
Ownership is an implementation observation, not a language theorem.

## Bounds and remaining work

The command and distance counters each start at most 16,793,840 and
stay within that range, including across type changes. The literal
counter cannot help an empty-output transition. Thus the stage rank
is at most 33,587,681. The lexicographic measure is

```text
(absolute credit − committed bytes + unread bits, stage rank).
```

Every successful progress step decreases it. Multiplying the first
coordinate by M = 33,587,682 and adding the rank gives a nonnegative
potential. Each input bit replenishes M units. `Resume.total`
telescopes the potential, bounding successful transitions plus terminal
pauses over any number of deliveries by

```text
delivery count + M × (8 × compressed bytes + committed output bytes).
```

The coefficient is deliberately loose. This is a bound on state-machine
transitions. Work inside a production includes parsing codebooks, list
traversals, copying and possible re-parsing after a pause. A split in
a long stored block or insertion may repeatedly revisit the same
bytes. The terminal history is still a full output array and the suffix
can include a whole incomplete production. This prototype proves
partition invariance and a logical output cap. It does not establish
constant physical memory or a linear instruction count under arbitrary
delivery schedules.

## Reproduce

`lake test` checks 614 three-way partitions, empty calls, corrupted
input, cap failures and byte readiness. The vector from
`lake exe Vectors br-interrupt </dev/null` is
`82 00 00 00 54 90 50 a0 12 80 02`. Its coded header ends at bit 78.
After nine octets zero bytes are available. After ten octets there
are two literal bits, enough for AB, and zero complete commands.
The final byte gives ABABA. Both Lean and Brotli CLI 1.2.0 recovered
the five bytes.

Run the [Brotli vector protocol](Corpus.md#brotli) with
`Vectors unbr-chunks 1100000 4096` for the 44 complete inputs and
`Vectors unbr-chunks 2048 1` for the 44 prefixes. All passed. The
unoptimized checkpoint version also completed all four full
kennedy.xls vectors within the same qualification cap. No timing
comparison is inferred.

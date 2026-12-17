# Twelve classes for exact Zstandard sizing

This work asks which parts of each entropy state affect the lengths
of future encodings. The result is specific to the
[predefined tables in RFC 8878](https://www.rfc-editor.org/rfc/rfc8878.html#section-appendix.a)
and our deterministic choice of the last predecessor. The three original
states have 64 × 32 × 64 = 131,072 possible triples. A calculation
of exact update widths needs **12 classes**. Computing the bit patterns
still uses the full encoder.

## Observation and discovery

A query starts at a known successor and supplies sequences in reverse
encoding order. Observe the sum of LL, OF and ML transition widths.
The class is for this observation. It excludes the repeat-offset
resolver, column descriptions, and accumulated cost. Extra bits depend
on the input sequence alone. The model asks for the total on every
finite query, including one-step inputs. It does not allow shifting
a state-dependent constant into some other cost account.

This is a specialization of finite-state equivalence. For broader
context on transducer minimization and moving output weights, see
[Mohri, Finite-State Transducers in Language and Speech Processing](https://cs.nyu.edu/~mohri/pub/cl1.pdf).
No priority claim is implied.

[Machines.lean](../Machines.lean) begins with one class per column and
refines by the list of (predecessor class, emitted width) pairs over
all symbols. It assigns new class numbers in first-seen order and
stops on equality. The reference transition is the independent linear
predecessor search. Run `lake exe Machines --rows` to reproduce the
small numeric tables. There are 2,304 LL transitions, 3,392 ML
transitions and 928 OF transitions in the cross-check.

| Column | After one refinement | Stable | Class of state y |
|---|---:|---:|---|
| LL | 2 | 4 | floor(y/16) |
| ML | 2 | 3 | min(2, floor(y/16)) |
| OF | 1 | 1 | 0 |

[ZstdQuotient](../RCompress/Algorithms/ZstdQuotient.lean) checks every
original LL and ML cell against every intersecting 16-state interval.
Its proof starts from a successful full transition and derives the
projected predecessor and exact bit count. The OF width is already
[constant per code](SequenceWire.md). Each small table entry stores
eight times the next class plus the emitted width. The two rectangular
tables need 4 × 36 + 3 × 53 = 303 byte-valued entries. This counts
logical payload, excluding array metadata. There is no OF lookup table.

[The minimality theorem](../RCompress/Cost/ZstdQuotient.lean) is
independent of the discovery program. Any summary that answers even
five particular queries exactly for all valid successor states needs at
least 12 values. This holds when restricted to states produced by one
final sequence with explicit distance one, 1 to 18 literals, and match
length at most 14. Each class is attainable in this restricted family.
The probes below use triples (literal count, offset value, match length)
in encoding order.

| Probe | Query |
|---|---|
| 1 | (1,4,3) |
| 2 | (1,4,3), (1,4,3) |
| 3 | (0,4,3), (1,4,3) |
| 4 | (2,4,5) |
| 5 | (2,4,5), (2,4,5) |

The 12 vectors of five totals are pairwise distinct. `twelve_suffice`
provides the matching upper bound. This argument leaves open a smaller
model for a weaker observation such as a single rounded size at one
fixed alignment.

## Exact sizing and the last sequence

[The sizing pass](../RCompress/Formats/Zstd/Sizing.lean) folds from the
end. Seed both projected columns at zero. For the last sequence update
the classes but discard the transition width. Include all extra fields.
For earlier sequences add the two lookup widths and OF width. Let K
denote the resulting bit count and Q the number of sequences.

* Q = 0 costs one byte and preserves the old tables.
* Otherwise charge one to three count bytes, one mode byte and
  floor((17 + K)/8) + 1 bytes for initial states, payload and end marker.
  In particular, an aligned payload still needs a marker byte.
* Predict raw and RLE literal headers from their lengths. Test equality
  against the first literal with a universal predicate over the pool.
  Empty and one-byte pools use the raw path.

`tally_eq` connects the smaller states to the original `encodeChain`,
including the bit count. `size_eq` and `literal_eq` compare full sizes
with serialization. Successful predefined encoding is the precondition.
[The scratch bounds](../RCompress/Cost/ZstdSizing.lean) give
13 · max(Q − 1,0) ≤ K ≤ 77Q. A nonfinal LL and ML update each costs at
least four bits. The OF update together with its extra bits costs at
least five. At most 60 extra bits and 17 update bits are possible per
sequence. For the [grouped block limit](ZstdGroups.md) of 43,690
sequences, the state needs four bits, the count 16 and K + 17 at most
22. Reserve 42 bits for these fields before any alignment. This does
not count commands, stored literals or tracebacks. Processing time
is linear in Q for these fixed alphabets. The formula does not bound
the Lean runtime stack of a specific compiler build.

## Pipeline alternatives

[Preview](../RCompress/Pipeline/ZstdPreview.lean) keeps the literal pool,
assigned sequences, outgoing tracks and predicted size for a proposal.
Only the winning compressed offer is serialized. Plain storage wins
ties. An ordered tree of proposals keeps the left child on a tie.
`frame_eq` proves byte equality with the entire eager frame, even when
different winning blocks cause different repeat histories within it.

[Screening](../RCompress/Pipeline/ZstdScreen.lean) adds two guards.

1. No compressed offer can cost less than two payload bytes. Skip
   parsing if the incumbent costs at most two.
2. After parsing, use the exact literal size, Q and the 13(Q − 1)
   lower bound to reject a trial before pricing aliases. This works
   because the assignment optimizer preserves Q and the literal pool.
   Update the threshold on each strict improvement.

`race_eq` proves the result for all thresholds and tree shapes.
`guarded_frame` proves whole-frame byte equality. Keep the tickets
immutable until selection. Do not install the tracks of a discarded
proposal or change the order to break ties accidentally.

## Cost sensitivity

[Preview.csv](Data/Preview.csv) contains 99 workload configurations.
[The observer](../PreviewStudy.lean) deliberately materializes each
trial to validate the forecast. The recorded counts describe the three
abstract schedules. The stage model charges a comparison for each
screen guard, two class lookups per forecast sequence, three indexed
predecessor lookups per emitted sequence and p per candidate payload
byte materialized. It does not charge the one final wire common to
all three paths separately. Excluded costs include search, repeat
optimization, literal equality checks, bit moves and allocation. The
indexed predecessor assumption is separate from Lean's linear reference
search. See the [FSE layout work](FSE.md).

Write A for all proposed sequences, P for the number forecast after
screening, W for sequences emitted by winners, U for total compressed
trial payload bytes, V for winner payload bytes and G for guard checks.

| Schedule | Charge |
|---|---|
| eager | 3A + pU |
| defer | 2A + 3W + pV |
| screen | G + 2P + 3W + pV |

[Break-even proofs](../RCompress/Cost/Preview.lean) show that for p = 0,
deferral beats eager exactly when 3W < A. Screening beats deferral
exactly when G < 2(A − P). Against eager the screening threshold is
G + 2P + 3W < 3A + p(U − V).

Frontiers minimize guards, lookups and candidate payload bytes
separately within each workload and proposal set. Eager alone survives
60 cases, eager and defer survive 33 and all three survive six.
With both parsers on alice29.txt at 128 KiB, defer reduces U from
149,902 to 71,009 bytes but raises lookups from 132,270 to 146,902.
At p = 1 the model favors defer. For the priced greedy proposal
alone, eager needs 73,548 lookups and defer needs 122,580 while
materializing the same bytes. A 4 KiB uniform block is the opposite
extreme. The screen skips both parses with two guards. Most Canterbury
configurations never trigger either early rejection. Keep the eager
path available. There is no implied native performance ranking.

## Reproduction

Use the [preceding study](ZstdPrices.md) to prepare all three eager
configurations. The two passes each produced 99 byte-identical streams.
Both the Lean decoder and Zstandard CLI recovered the source. Tests
also exercise nested trees, count and header boundaries, and the
maximum number of assigned sequences.

```bash
set -euo pipefail
lake build
lake test
lake exe Machines
lake exe PreviewStudy
.lake/build/bin/PreviewStudy .research-cache/corpus/*.bin > .research-cache/preview.csv
cmp .research-cache/preview.csv Research/Data/Preview.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  for b in 4096 32768 131072; do
    for m in priced dp portfolio; do
      for step in preview screen; do
        out="$f.$step-$m-$b-16.zst"
        "$v" "zstd-$step" "$m" "$b" 16 < "$f" > "$out"
        cmp "$out" "$f.estimate-$m-$b-16.zst"
        "$v" unzstd 1100000 < "$out" | cmp - "$f"
        zstd -qdc < "$out" | cmp - "$f"
      done
    done
  done
done
```

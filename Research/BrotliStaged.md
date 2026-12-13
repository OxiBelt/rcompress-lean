# Continuing within Brotli coding headers

A maximum-size [coding header](BrotliHeaderLimit.md) forces a
whole-production client to retain up to 2,905,153 bits.
[Shifted streams](BrotliInput.md) make this occur at a byte
boundary. The previous cap controls memory but permits repeated
decoding of all earlier trees. This study replaces that pause
with a continuation at the first unread field.

## Semantics

`Wire.Script` is a finite tree of reads. A node contains an
atomic `Grammar` and a function from its result to a continuation.
An index selects the result type. A script can return a value or
reject. Executing the tree is structurally recursive, so zero-bit
productions need no artificial progress requirement. A caller can
still feed arbitrarily many empty packets. No liveness assumption
about the source is part of the proof.

The denotation `sequence` interprets this tree as a grammar.
`Models n k s g` relates the script to a separate target grammar
g. It proves equality of reads, including the exact remaining
bits, an upper bound n on the length of each atomic production
and a bound k on the number of successful reads along a path.
`Models.bind` needs the continuation argument only for values
that can actually be read. This matters for field-dependent
limits. `scan` follows successful reads immediately. On a miss
it parks with the unread bits when fewer than n remain.
Otherwise it rejects, by the atomic extension theorem.

`Script.correct` tracks every possible future from a single
scan. `Valid.feed`, `Models.drive` and `Models.refines` extend
this to packet lists. `Trial.result` collapses invalid and
incomplete states to the same absent final result as g. The
live protocol keeps the distinction. A finished trial returns
its value and leftover bits. A client should transfer the tail
immediately. Continuing to append data after completion is
supported by the mathematical interface but retains that tail.
For an empty packet list the driver performs one empty scan to
handle a grammar that can read the empty word.

## Instantiation and cost

The [Brotli scripts](../RCompress/Formats/Brotli/Staged) retain
the small block-type grammars as units. They read each context
run separately, accumulating a reversed list. The count of
unfilled entries decreases even when a code is a singleton.
They parse one prefix tree at a time. `Script.distribute`
moves the validity check on a list of distance trees into each
read. Without this step a nominal large-window alphabet of
1,128 positions would overstate the 1,056-position active cap.

`Staged.model` proves the combined bounds by composing these
units with `Models.bind`. `Staged.exact` gives equivalence to
`Brotli.coding` with the same large-window flag. This is a
coding-header component. `Pipe literal` still uses the
[guarded whole-header decoder](BrotliInput.md) at this milestone.

| Read group | Maximum completed calls |
|---|---:|
| Three categories, postfix, direct, mode vector and two tree counts | 8 |
| Literal context runs plus RLE field, tree and transform flag | 16,387 |
| Distance context runs and corresponding control fields | 1,027 |
| Data trees | 768 |
| Total | 18,190 |

The largest atomic prefix header costs 72 + 5k bits at k active
positions. Command trees dominate in ordinary mode (k = 704).
Distance trees dominate in extended mode (k = 1,056). A pause
retains at most 3,591 or 5,351 bits respectively. These numbers
measure unread input. The parser must also retain partial semantic
objects, including the constructed trees, mode data and up to
16,384 literal or 1,024 distance map runs. This prototype can
hold both the run representation and a decoded map during
conversion. Account for temporary arrays and captured values
before assigning memory in a port.

`Staged.bound` applies even to malformed input. For P packets
it gives at most 18,190 + max(1,P) attempts and total retained
bits at most max(1,P) times the per-pause bound. A completed
call to a grammar is one dispatch regardless of its internal
cost. The reference parser can do many nested reads within
one dispatch.

## Comparative theorem

Charge each packet boundary for the number of pending bits
saved for the next call. This models a contiguous queue that
copies the old prefix on refill. For an accepted header ending
with a nonempty last packet, every earlier cut is a strict
prefix. The restart script must save precisely the cumulative
length at each such cut (`Script.whole_price`). Each staged
save is bounded by the smaller of that length and n − 1.
There is no save on completion. `Models.vsWhole` proves the
resulting weak inequality for any valid decomposition and a
strict inequality when a proper cut has cumulative length at
least n > 0. `Staged.cheaper` instantiates it for this format.
The theorem compares saved bits, with no premise that decoding
time is proportional to them. Zero-copy slices change the
interpretation of the charge.

## Experiments and negative result

```bash
set -euo pipefail
lake build ScriptStudy
lake exe ScriptStudy --oracle
lake exe ScriptStudy --profiles | cmp - Research/Data/Script.csv
```

The oracle checks all binary words through ten bits, all ways
to place nonempty packet boundaries and both flags. The empty
word uses an empty packet list. These 1,398,102 checks focus on
early failures and incomplete inputs. Another 512 cuts include
empty packets and exact unconsumed suffixes on complete
one-byte-output probes across all 64 ordinary distance layouts.
It also checks 64 truncations and 448 single-bit changes. The
target grammar rejected 352 of those changes. A mutation alone
does not imply a malformed header.

[Measurements](Data/Script.csv) use the maximum headers. The
runner verifies the exact 18,190 completed reads and constructs
a separate cut one bit before the end of the longest relevant
tree. Both bit ceilings are attained. With a fixed packet size
w, r packets and no trailing payload, whole-header retention
is w(r−1)r/2. This evaluates the proved restart cost directly.
The staged counts are actual Lean counters. The joined-peak
column uses the safe upper bound min(header size, w + peak
saved) for staged input.

| Mode, 256-bit packets | Restart saved bits | Staged saved bits | Restart calls | Staged calls |
|---|---:|---:|---:|---:|
| Ordinary | 9,618,290,176 | 10,991,250 | 8,669 | 26,858 |
| Extended | 16,484,921,856 | 21,738,082 | 11,349 | 29,538 |

Each profile has its own Pareto frontier over attempts, aggregate
joined bits and the joined-peak bound. At one packet the whole
reader matches retained input and uses one outer call. It
dominates the staged reader on these axes. A policy that
always stages maximally ignores this tradeoff. These artificial
workloads establish no native throughput or file-population
frequency.

## Porting notes

Use an explicit field discriminator, remaining counters and
vectors for completed fields. A failed read must leave its
input intact. Commit an item only on successful atomic decode.
Preserve run order when reversing accumulators, check every
distance tree and keep map coverage checks after the transform.
Keep the last symbol of an unfinished code in the queue. Do
not discard bits just because a refill crossed a byte boundary.
For a caller with a whole frame available, compare a direct
attempt and fallback against the staged-only policy, charging
failed speculative work explicitly.

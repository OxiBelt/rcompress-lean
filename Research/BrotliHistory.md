# Growing history and independent copy delivery

[Resumption](BrotliResume.md) specifies the full committed output at
a checkpoint. A decoder that has already delivered those bytes can
keep a smaller state. Shared Brotli adds an important complication.
A dictionary copy may need history that would normally be evicted
while that very copy is being delivered.

## Bank invariant

Split the logical history h into a delivered prefix and an array
owned by the present call. Maintain a growing circular array of the
last W bytes of the prefix, W equal to the maximum of two and the
actual window. The lower bound of two keeps both context bytes even
in a small synthetic environment. The authoritative distance limit
still uses the actual window and total history length.

[TapeReach](../RCompress/Core/TapeReach.lean) connects the growing
representation with the earlier [indexed replay](IndexedHistory.md)
and proves that the occupied ring plus new output contains at least
the permissible chronological window. [BrotliTape](../RCompress/Pipeline/BrotliTape.lean)
tracks delivered length and recent offsets. The invariant implies
exact previous bytes, including zero for missing context. Draining
returns new output and leaves exactly min(W, total bytes) logical
ring cells, with an empty pending output. Array allocation capacity
and persistent snapshots retained by other owners are excluded.
Space grows with the bytes seen, even if WBITS is 62.

[BrotliTransfer](../RCompress/Pipeline/BrotliTransfer.lean) applies
an already checked instruction to this bank. The proof uses the
existing separation between parsing, validating source ranges
and committing the output effect. It covers final insertions,
local copies, dictionary copies and transformed words. In
particular the copy distance may exceed the number of ring cells
when part of the source lies in the newly staged bytes.

## A virtual period

Suppose the actual accessible window is H of length L, a suffix
of h. A shared copy starts j bytes before this window. Its
distance d is j+L. Let D be the last j dictionary bytes.
[RFC 9841 §3.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.2)
continues a copy past the dictionary end from the beginning
of the window. The modeled continuation follows ordinary overlap
semantics. [SharedPeriod](../RCompress/Spec/SharedPeriod.lean)
proves the entire output is the prefix of length n of the infinite
repetition of D followed by H. This covers n ≤ j, an initially
empty H, and multiple wraps. A purely local copy takes j = 0
and H equal to just the last d bytes.

1. Freeze the history **after** literal insertion. Keep references
   to the old ring, staged output and dictionary. Validate the
   distance, copy size and output budget before delivery.
2. At offset i compute phase u = i mod d. If u is below j, select
   dictionary byte dictionarySize − j + u. Otherwise read back
   d − u from the frozen history. A frozen read can use a current
   output array followed by a ring lookup.
3. For a pull of q bytes starting at i, emit min(q,n−i) bytes.
   [PhasePull](../RCompress/Algorithms/PhasePull.lean) computes
   the starting phase once and increments it with a wrap test.
   [PeriodicSource](../RCompress/Algorithms/PeriodicSource.lean)
   proves each lane equivalent to the scalar root of its dependence
   chain. [PullSchedule](../RCompress/Spec/PullSchedule.lean)
   proves the complete output and cursor position for arbitrary
   quotas and equivalence for masked waves of any width.
4. Commit history for subsequent commands and update recent state
   once. [PeriodicEffect](../RCompress/Pipeline/PeriodicEffect.lean)
   proves that appending the resulting bytes gives exactly the
   original commit. The ordinary path stages the whole effect.
   The independent pull model describes delivery during an effect.
   An efficient final ring refresh is a separate question.

The per-pull loop takes one source read and one output push per byte
in this model. Quotas require no padding, overshoot, rewind or
feedback from the emitted portion. The caller must retain the frozen
state until the final consumer is finished. The plain-source
prototype for literal lists uses list slicing. It can traverse old
prefixes on repeated requests. The constant-time lane claim applies
to periodic sources with indexed arrays.

## Information loss from premature eviction

Take WBITS 10, W = 1,008. Let X be any k bytes, 1 ≤ k ≤ W, followed
by W−k zeros. Store this full window in a raw block. A second block
requests 2k bytes at distance W+k, with an external dictionary D of
exactly k bytes. The output of that copy is D then X.
[Backfill](../RCompress/Formats/Shared/Backfill.lean) gives the
constructive general raw-plus-copy writer and decoder proof.

If the caller has already written the first k copy bytes into its
rolling history, it now holds W−k zeros and D for **every** X.
The next k bytes must distinguish all X. Thus any method that sees
only that updated chronological window and a side state must have
at least 2^(8k) distinct side states. Saved input, earlier output,
a noncanonical cursor and external memory carrying information
about X count as side state. Storing X verbatim attains the lower
bound. [Evicted](../RCompress/Cost/Evicted.lean) proves the word
family, identical retained suffix, counting bound and attainment.
Keeping the old window frozen is one way to avoid this extra copy.

Brotli CLI 1.2.0 rejected the nine crossing fixtures below at k in
{1,2,3,4,16,63,128,511,1008}. Each paired control substitutes a
dictionary D followed by X, starts 2k bytes before the window
and requests the same 2k output. The CLI recovered all controls.
Lean recovered both sets and rejected truncations and one-byte
budget shortfalls. This extends the earlier
[interoperability discrepancy](SharedDictionary.md#reproduction-and-interoperability)
to saturated windows. Keep the [split strategy](SharedSplit.md)
available when targeting that decoder. These tests do not establish
the behavior of other versions.

## Exact buffer and call frontier

For n bytes, peak quota q and b calls, feasibility is precisely
n ≤ qb. This allows unused slots and arbitrary per-call quotas.
[PullFrontier](../RCompress/Cost/PullFrontier.lean) proves the
equivalence both ways. [QuotaExact](../RCompress/Cost/QuotaExact.lean)
connects it to executable delivery. For n > 0, both dimensions
must be tight for nondominance. Set s to the integer square root
of n−1. Enumerate

* (i, ceil(n/i)) for each i from 1 through s,
* the swapped pairs,
* (s+1,s+1) exactly when s(s+1) < n.

The first two sets are disjoint since each long dimension exceeds
s. If both dimensions exceed s, the diagonal pair already suffices.
[PullGrid](../RCompress/Algorithms/PullGrid.lean) proves completeness,
uniqueness and the exact count. The work after one square root is
linear in the number of returned pairs, at most 2s+1. Demand zero
has only (0,0). At 16,777,216 bytes there are 8,191 points.
`uniformPicks` converts an arbitrary fixed quota to a minimal one
with unchanged call count. For example, 4,097 bytes with quota
4,096 require two calls. A quota of 2,049 suffices.

## Read traffic and experiments

For a fixed source, exactly floor(n/d)t + min(t,n mod d) reads
target the first t bytes of a period. Evaluate it at j and
max(j,d−stagedBytes) to separate dictionary, ring and current
array accesses. [PhaseReads](../RCompress/Cost/PhaseReads.lean)
proves the three counts against lane locations.

[History.csv](Data/History.csv) compares isolated delivery with
no previously staged bytes. The staged implementation reads up to
one period from the immutable inputs and uses feedback from new
output for the rest. A pull implementation reads only the immutable
sources. Each workload minimizes peak additional delivery buffer,
call count, dictionary reads, ring reads and feedback reads. The
frontier tests the sampled rows against each other **and** checks
the exact capacity/call frontier, including absent quotas. Of 645
rows over 112 workloads, 594 survive. The model excludes final
ring refresh, caller storage and branch, division and allocation
costs. Time to first complete delivered buffer is represented by
its byte count, with no claim about elapsed time.

At L = 1,008, j = 64 and n = 16,777,216, staging uses 64 dictionary
reads, 1,008 ring reads and 16,776,144 feedback reads. With a
4,096-byte pull buffer there are 4,096 calls, 1,001,664 dictionary
reads, 15,775,552 ring reads and no feedback. Choice depends on
where these reads land and on the desired release profile.

The grid oracle agreed on 40,425 pairs through n = 48 and 422
minima. The copy oracle checked 72,810 cases and 218,430 partial
pulls, including 9,801 cases with a rotated ring. The separate
instruction test checks 240 steps, absolute size, previous bytes,
recent offsets, sparse growth and drains. This layer verifies the
history and delivery components separately from parser storage.

## Replay

```bash
set -euo pipefail
lake build HistoryStudy
h=.lake/build/bin/HistoryStudy
$h --oracle
$h --curves | cmp - Research/Data/History.csv
$h --grid 16777216 > .lake/large-pulls.csv
$h --vectors .lake/history
for f in .lake/history/*.br
do
  if brotli -dc -D "${f%.br}.dict" "$f" > .lake/history-check.bin
  then
    cmp .lake/history-check.bin "${f%.br}.bin"
    [[ "$f" == *control-* ]]
  else
    [[ "$f" == *spill-* ]]
  fi
done
```

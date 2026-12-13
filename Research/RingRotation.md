# Optimal rotation of a saturated LZ ring

The [independent copy reader](BrotliHistory.md) can deliver an
arbitrarily long overlapping copy while keeping the old ring
immutable. What is the least amount of ring state that must be
rewritten when the copy finishes?

Consider a full ring of w positive cells holding arbitrary history
H, oldest first. A copy at distance d > 0 emits n bytes. If d > w
assume an external dictionary with at least d−w bytes. A single
cursor determines chronological order. It may move freely. Charge
one write to change one ring cell, including when using a vector or
bulk operation. The selected cursor and addresses to write depend on
lengths and distances, independently of input values. Permit random
access to old cells and dictionary while constructing the update.
Count all emitted bytes, reads and scratch storage separately.

## Closed form

Let s = n mod d. All subtractions here use natural numbers.

| Condition | Minimum ring writes |
| --- | --- |
| d < w | min(n, max(w−d, min(s, w−s))) |
| d = w | 0 |
| d > w | min(w, s, d−s) |

The ordinary-copy result is easy to miss. At w = 1,008, d = 1,007,
n = 1,001, moving to a different cursor requires only seven writes.
At d = w the whole update can be a change of cursor. If d is
smaller, at least w−d old positions eventually leave the period.

The proof is for a saturated window and a single chronological
cursor. It permits choosing any relative rotation, including
nonstandard rotations. Arbitrary remapping tables, value-dependent
checks, changed layouts, compression of the retained state and
deferred reconstruction lie outside the lower bound.

## Derivation

Measure physical addresses y from the **old** cursor. Old H[y] has
label y. Older dictionary locations in a needed suffix have labels
w, w+1, … . In the logical string H followed by the copy, a position
x below w still has label x. At x ≥ w let u = (x−w) mod d. If u
is below d−w, the label is w+u. Otherwise the label is w−(d−u).
[CycleLabel](../RCompress/Spec/CycleLabel.lean) proves that at
0 ≤ y < w the label equals y exactly when

    x = y,  or  w−d ≤ y ≤ x and x mod d = y mod d.

[CycleMeaning](../RCompress/Spec/CycleMeaning.lean) proves this
against the actual replay over the old window and external suffix.
The target position at new logical index i has x = n+i.

At relative cursor c, old physical address y is read at logical index
y−c if y ≥ c, or w+y−c otherwise. Insert this expression into the
label test. [CycleCounts](../RCompress/Cost/CycleCounts.lean) proves
the following exact numbers of unchanged cells.

* On [c,w) there are w−c if c = n. Otherwise there are
  w−max(c,w−d) if c < n and c mod d = s, zero in the remaining cases.
* On [0,c) there are c−(w−d) if c mod d = (n+w) mod d and zero
  otherwise.

For d ≠ w these give two possible lower bounds on work. Call their
minimum M.

    F = min(w, n, max(w−d, s))
    B = min(w, max(w,d)−s)
    M = min(F,B)

When only the upper interval contributes to reuse, writes are at
least F. When only the lower contributes, they are at least B.
If both contribute for d ≠ w, then 2d ≤ w and at most d cells
remain unchanged. The resulting lower bound is at least M as
well. [CycleLower](../RCompress/Cost/CycleLower.lean) proves all
three cases. For d = w the cursor shift s keeps every cell.

[CycleOptimum](../RCompress/Cost/CycleOptimum.lean) attains the
bound. When F ≤ B, choose c = n for n ≤ w−d. Otherwise choose
c = s if s < w, zero if it is outside the ring. When B < F, use
c = w−(d−s). The [closed forms](../RCompress/Cost/CycleCorollary.lean)
follow by distance regime. These choices require a bounded number
of arithmetic operations, one remainder value and no cursor search.

## From positions to actual bytes

For any cell that fails the label test, mark just that original
position with byte one, and put zeros everywhere else. Its target
value is zero. [CycleForced](../RCompress/Spec/CycleForced.lean)
proves that any fixed write pattern valid on all byte strings must
therefore include this cell. This argument works when w exceeds
the number of byte values. Each omitted cell can be challenged with
its own input.

[CyclePlan](../RCompress/Algorithms/CyclePlan.lean) returns the
relative cursor and up to two disjoint strips of old chronological
addresses. The strips are precisely the complements of the two
reuse intervals. Their combined length is M, or zero at equal
distance. Each strip may itself wrap physically.

1. Compute both payloads from the old immutable state. Each
   payload index maps through the new logical positions and source
   labels. Dictionary labels use the actual dictionary suffix.
2. Release the old reader. Write the two strips in the original
   coordinates, then install the new cursor.
3. Keep full occupancy. The new read function agrees with the
   chronological suffix at every valid distance.

[RingStrip](../RCompress/Core/RingStrip.lean) verifies indexing and
preservation outside the strips. [RingPatch](../RCompress/Core/RingPatch.lean)
and [RingEnd](../RCompress/Core/RingEnd.lean) prove the array
implementation, exact scratch size and retained state.
[CycleReplay](../RCompress/Spec/CycleReplay.lean) lifts the proof to
arbitrarily long prior output and oversized external dictionaries.
The implementation takes M source reads, M temporary entries and M
logical ring stores. Compiler copies of shared arrays, vector
instruction counts, alignment and memory traffic at cache-line
granularity are not accounted for.

## Admission and two callers

The suffix baseline writes min(w,n) cells. For ordinary d < w the
strict improvement test is exactly

    n > w−d  and  2n > w.

No division is needed for these two tests. At equal distance every
positive length saves. With d > w a short command n < d saves when
d−n < min(w,n). For n ≥ d with d < 2w there is always a gain.
Otherwise the phase must be below w or within w of the period end.
[CycleGate](../RCompress/Cost/CycleGate.lean) proves equivalence
including ties. A general obstruction is n ≤ w/2 with d ≠ w.
This includes all DEFLATE matches in a 32,768-byte ring and
Zstandard matches of at most 131,072 bytes in a ring of at
least 262,144. Check distance legality separately, especially
[Zstandard's boundary profiles](ZstdSources.md).

[Refresh](../RCompress/Pipeline/Refresh.lean) and
[GuardRefresh](../RCompress/Pipeline/GuardRefresh.lean) maintain
a growing ring. On a full ring the guarded choice always attains
the minimum. A cold ring uses an ordinary suffix commit. If output
has been released, regenerate only its last min(w,n) bytes on
the fallback. If it is still available, use it directly.
[CycleReplayToken](../RCompress/Algorithms/CycleReplayToken.lean)
connects the second option to entire LZ streams, including arbitrary
preset histories, malformed tokens and zero-capacity cases. Always
apply wire and budget checks before a copy. The token evaluator
itself has no output cap.

## Experiments and decision guidance

The independent [oracle](../RotationStudy.lean) copies integer
positions into a growing array one at a time, extracts the last
window and counts mismatches for every possible rotation. It does
not call the label function for the reference. All 24,056 problems
matched at 399,600 candidate rotations. The ring replay was also
checked on bytes at all those starting cursor positions, plus
19,152 growing states. The selected cursor differed from the
ordinary shift in 16,032 problems. The grid needed 164,694 writes
versus 320,725 for the ordinary suffix method.

[Single-copy fixtures](Data/RotationCases.csv) and [Canterbury
rows](Data/Rotation.csv) compare four policies for each workload.

| Policy | Action |
| --- | --- |
| suffix | Commit the last min(w,n) output bytes |
| equal | Plan only for d = w |
| all | Plan every saturated copy |
| test | Apply the exact strict-improvement test before planning |

The frontier minimizes copy writes, admission tests, plan evaluations
and peak extra patch bytes with output available. Charge one test
for equal-only and two for general local admission at each saturated
copy, even when it short circuits. A plan is a complete calculation
of strips and cursor. The ordinary commit also has control overhead
outside this model. Output writes, ring initialization, literal
updates and input search are common to all four and excluded.
259 of 396 corpus rows survive, including equivalent policies when
no copy sees a full ring.

The 99 corpus parses use the verified greedy graph with 65,536
slots and depth eight. Limits are DEFLATE (32,768, 3, 258),
Zstandard inclusive with windows 1,024, 32,768 and 262,144, minimum
three and maximum min(window,131072), and Brotli with windows
1,008, 2,032, 4,080, 65,520 and 4,194,288, minimum four and maximum
16,777,216. These are token-level workloads. They do not assert
that all tokens would fit unchanged into specific entropy-coded
block boundaries. Each emitted copy and each final window is checked
against the actual input.

Of 2,674,412 copies, 2,063,838 reached a saturated ring. Only 376
could save writes and 236 of those were equal-distance rotations.
There were no gains on the DEFLATE parses. The exact policy cut
22,182,951 writes to 22,164,911. Most synthetic savings did not
carry over. In a future implementation test workloads with known
long runs before adding the machinery to common short-copy paths.
A cheaper equality-only check has a different opportunity cost,
and no target throughput conclusion follows.

## Replay

Prepare the [corpus](Corpus.md), then run the following at the root.

```bash
set -euo pipefail
export LC_ALL=C
lake build RotationStudy
r=.lake/build/bin/RotationStudy
$r --oracle
$r --examples | cmp - Research/Data/RotationCases.csv
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $r "$f" > .lake/part.csv
    if [ "$first" = yes ]; then head -1 .lake/part.csv; first=no; fi
    tail -n+2 .lake/part.csv
  done
} | cmp - Research/Data/Rotation.csv
```

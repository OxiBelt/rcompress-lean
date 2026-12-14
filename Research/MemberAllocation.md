# An exact file-wide edit budget for aligned joins

Several independently verified raw payloads need to be
opened before a final operand is appended. Reuse their
compressed data in order. Each internal boundary must
be byte aligned. Limit the number of inserted empty
blocks *per boundary* and the number of rewritten source
bytes *over the entire prefix*. The last operand is
handled separately. The prefix on its own is deliberately
unterminated.

The caller supplies a positive per-boundary cap. The
[spelling relation](../RCompress/Spec/OpenExpense.lean)
allows every legal empty-block insertion at that cap.
Each segment starts aligned and ends aligned. The cost
of edits compares corresponding source offsets within
each operand. Bytes are not recharged just for being
relocated in the final output. This model is suitable
for output composed from immutable ranges and owned
literals. It is distinct from the [shift scheduling
problem](JoinSchedule.md), where component boundaries
may have any bit offset.

## Exact reduction and reconstruction

The array and mark in each ticket refer to one
validated component. Use the [marginal report](EditBenefits.md)
to compute its mandatory edits, optional gain and
baseline length. That length is the minimum aligned
length plus the optional gain. With a one-edit
impossibility, the minimum already requires two
edits and the gain is zero.

Let D be the sum of mandatory counts and B the sum
of baseline lengths. Keep the ordered list X of
benefits. [OpenStep](../RCompress/Algorithms/OpenStep.lean)
proves two translations at each component. For every
legal insertion one ticket choice is no worse in
either price. Conversely a ticket can be spent with
the exact marginal cost and saving on actual compressed
bytes. [OpenBound](../RCompress/Cost/OpenBound.lean)
combines the first translation. Any solution that
uses at most D+k edits has length at least B−F(k),
where F is the [exact sublist optimum](EditThreshold.md).

[OpenBuild](../RCompress/Algorithms/OpenBuild.lean)
executes the ordered Boolean decisions, constructing one
source and edit descriptor per boundary. It proves that
the transmitted bytes meet the insertion specification,
and the counts and prices agree with the assigned choices.
[OpenAllocate](../RCompress/Algorithms/OpenAllocate.lean)
closes the optimization proof. For a byte-edit budget M,

- reject if M < D,
- otherwise spend D+min(M−D,m) edits and emit exactly
  B−F(M−D) bytes, with m the number of positive gains.

[OpenFront](../RCompress/Cost/OpenFront.lean)
proves that the curve consisting of
`(D+j, B−F(j))` for j = 0…m is precisely the Pareto
frontier of the *unrestricted filler relation* at the
given block cap. Every selected plan is efficient.
No scalar utility or cross-workload ranking enters
this proof.

## Executable handoff

Use the namespace `RCompress.Deflate.Allocate`. Given
a list of validated entries to open, call `offers cap`
once, then `curve` for the full price table and
`choose cap changeCap` on the same tickets to materialize
one plan. `plan` combines construction and selection.
Entries are valid when they come from the successful
[gzip file collector](MemberCursor.md).
Enforce the same positive block cap at ticket construction
and selection. The convenience path rejects cap zero.
A single-pair aligned operation can check cap zero
separately. Keep the last raw operand out of the ticket list.

The current prototype builds an array per raw operand.
A future implementation can use the input buffer directly
with validated offsets. Once the marks exist, the component
reports, histogram, tie pass and descriptor construction
are linear in the number of components under bounded
counter arithmetic. The histogram alone cannot identify
the selected members. Keep marks and source handles
through the tie pass, or regenerate them. Value queries
can use the [capped representation](Saturated.md).
Emitting a contiguous array is a separate output-volume
cost. Storing ranges does not by itself remove those
copies at the sink.

## Independent checks

[AllocStudy](../AllocStudy.lean) constructs one real
payload per joint report at the saturated cap. For
block caps 1, 2, 3 it tests every ordered list of those
payloads through length three. An independent finite
oracle prices emitted fixed sequences, stored aligners
after fixed blocks with every possible ignored gap,
and the 128 constrained dynamic examples. It compares
actual source bytes and considers the Cartesian product
of the distinct local price pairs. The proof covers
arbitrary legal insertions beyond these test options.

The [check](Data/AllocateChecks.txt) covers 1755 input
lists and caps, 115624 price combinations, 13542 budgets
and 5099 efficient triples of workload, changes and size.
Every answer and every full frontier agreed.

For a second experiment, open one member at each of
the 255 possible phase/padding pairs. The following
are the two endpoints of each [frontier](Data/AllocateCurve.csv).
Each row is a different constraint set.

| Blocks per boundary | Points | Minimum edits | Bytes there | Edits at minimum size | Minimum bytes |
|---:|---:|---:|---:|---:|---:|
| 1 | 33 | 444 | 2881 | 476 | 2660 |
| 2 | 39 | 439 | 2862 | 477 | 2628 |
| 3 | 46 | 439 | 2813 | 484 | 2564 |

With one example of each report and cap three, the
seven prices run from nine changes and 105 bytes to
fifteen changes and 74 bytes. These short artificial
streams force every gain, including those absent in the
reference gzip corpus. They do not predict native
throughput or a preferred edit budget.

```bash
set -eo pipefail
lake build AllocStudy
lake exe AllocStudy --oracle | cmp - Research/Data/AllocateChecks.txt
lake exe AllocStudy | cmp - Research/Data/AllocateCurve.csv
```

# When both peak reductions are simultaneously tight

## Difference of maxima

Let A be the old whole-file maximum, F the buffered result with fixed
field accounting and S the streamed result. Let B be the maximum
admitted body length or any upper bound on it and W the corresponding
field width bound. Natural subtraction is truncated.

    S ≤ F ≤ A
    F ≤ S + (B−1)
    A ≤ F + W

[PeakOrder](../RCompress/Formats/Container/PeakOrder.lean) first proves these inequalities on the layout fold by induction.
`holds` lifts them to every accepted byte stream with B the minimum of
the configured body cap and the maximum varint value, and W = 9.
Using the observed bounds can sharpen the estimate.

A phase-wise reduction can be invisible in the global maximum.
`Visit` selects the exact debt before one chunk. If B ≥ 2 then
A = S + (B−1) + W holds **if and only if** some visit has all
four properties below.

* Its incoming debt is S.
* Its payload length is B.
* Its field length is W.
* Its additive streamed body charge is zero.

If A exceeds S, an old maximizing visit exists since the uncharged
final state is common to both readers. At a maximizing visit, each
inequality in the bound must be tight for the total difference to
be tight. Conversely such a visit directly supplies the lower bound.
This is `simultaneous`. Looking for the largest directory or merely a
large header queue separately is insufficient.

## Evidence and handoff

[KOrderStudy](../KOrderStudy.lean) constructs 54 early and 54 late files using empty raw resources,
six counts, and all nine widths for the directory length. All decode
with zero output credit. At ten rows and nine length bytes the late
file has A = 110, F = 101 and S = 40, reaching a difference of 70.
Its early counterpart gives 70, 61 and 42. The buffered reader favors
the early placement while the streamed reader favors the late one.
Compare actual costs on each workload. Reproduce [KOrder](Data/KOrder.csv) with `lake exe KOrderStudy | cmp - Research/Data/KOrder.csv`.

The bounds concern the defined variable storage. Extra registers and
entry descriptors, extraction work, and input-to-first-output delay
require separate evaluation.

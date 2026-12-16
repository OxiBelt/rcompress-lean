# Which ordered comparisons run during pruning

## Accounting for short circuits

The [preorder algorithm](WavePreorderPruning.md) tests an old
candidate against the incoming one first. A win ends the
insertion. A miss requires the reverse test and a recursive
call on the tail. A Cartesian product of candidates consequently
has little value for pricing the typical comparison path.

[PreferenceTrace](../RCompress/Algorithms/Waves/PreferenceTrace.lean) emits the ordered pairs in that control flow. `report`
checks the retained witnesses and exact length against the
earlier, separate work recurrence. Its bound and sharpness
therefore transfer. By induction on the transcript generator,
a different preorder agreeing on the recorded pairs must
make the same decisions, produce the same transcript and
leave the same row. Agreement on untested pairs is unnecessary.

## Diagnostic use

[WCallsStudy](../WCallsStudy.lean) replays against ascending numeric order wherever
the trace permits. At 32 distinct inputs, ascending and
descending keys take 62 and 31 tests. Equality takes 992.
Repeating three keys needs 32 tests of only four distinct
pairs. Reproduce [WCalls](Data/WCalls.csv) with `lake exe WCallsStudy | cmp - Research/Data/WCalls.csv`.

This instrument retains up to n(n−1) pairs and uses list
concatenation across insertion steps, allowing cubic diagnostic
copy work. Keep that cost out of the target search. A future
implementation could accumulate counters or stream events
without retaining the sequence. A trace certifies this invocation
only, so reuse across other rows needs a separate argument.

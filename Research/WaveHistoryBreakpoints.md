# A sharp width-only class bound

## The width bound

Keep R, the maximum original distance, even for copies that
could be forwarded internally. For a word of distance d with
effective length s = min(n,w), the final possible change of
operand is at most d+s−1 when s>d. In the remaining cases it
never needs a change. Since d ≤ R, intersecting the resulting
bounds and retaining the earlier universal bound gives

    H = min(max(R,2w−2), R + max(w−1,0)).

Cap further by the permitted application window. In [HistoryBreakpoints](../RCompress/Algorithms/Waves/HistoryBreakpoints.lean),
`span` and `ceiling_le` prove the limits. `count` uses the
strict order of the [keys](WaveHistoryEvents.md) and the number
of integers between the mandatory and useful limits. With
application ceiling A the number of keys is at most

    min(max(1,w), max(0,A+1−R)).

The result removes any dependence of this count on the token
count, largest length, or absolute address width. It still costs
work to classify the tokens. Even without a class walk, a dense
implementation can use an array indexed relative to R with
max(1,w) entries. A decision query on the narrowed range needs
at most ⌈log₂(max(1,w)+1)⌉ price probes, including the possibility
of no solution.

## Sharpness and checks

`run` and `sharp` use one valid match of distance one and
length max(1,w), with one seed byte. For each successive cap
up to this length the first newly direct lane changes the view.
The key count is exactly min(max(1,w),A). This argument is about
observable operands. It leaves open how often optimal prices
can actually change.

[WBreakStudy](../WBreakStudy.lean) checks 1,479 two-copy cases and six application ceilings
at each of forty widths. The narrower theoretical ceiling
eliminates 78,865 dense test positions in aggregate over 1,362
strict cases. Both traversals return the same 83,002 actual
keys. Reproduce [WBreak](Data/WBreak.csv) with `lake exe WBreakStudy | cmp - Research/Data/WBreak.csv`.

# Exact Pareto filtering on one ordered list

Let a candidate carry its physical identity and a projected
cost triple. Require queue and the difference between the
third and first coordinates to be nondecreasing along the
target list. The external list needs nondecreasing queue
and must precede every target in the directional inequality.
It need not be sorted internally on the difference.

[TradeScan](../RCompress/Formats/Container/TradeScan.lean)
combines the [advancing cursor](ContainerTradeStream.md)
with a suffix computation. On entry, expose all eligible
external competitors. Insert the current target only after
computing the minimum to use against it. On return, test the
minimum of the remaining targets in (queue,availability,file)
order. Delete the current row if either comparison is
strictly better. Propagate the suffix minimum including
the current row to its predecessor.

## Why this accounts for every competitor

The `Ready` invariant states that the external threat and
dominance within the remaining targets together describe
exactly the loss predicate of the full input. A single forward
transition moves the head out of that remaining set and into
the admitted minimum. The suffix can disqualify the current
row only at the same queue level. Its queue-first minimum
therefore handles the opposite direction, including equal
queue stretches. `correct` proves exact list equality to
the all-pairs filter. `against` supplies the starting
invariant and `alone` covers no external list.

This proof keeps all optimal input positions, including
different rows of equal cost. The implementation uses linear
recursion depth on the target list. A port can store the
forward refusal bit for each target, then accumulate the
queue-first suffix minimum in reverse and compact the flags
in original order. No suffix arrays are needed beyond those
bits, the candidate storage and the output. Final memory
layout and time per comparison remain open implementation
choices.

## Checks

[TScanStudy](../TScanStudy.lean) tests 68,832 target rows
across 1,296 workloads with increasing, tied and empty
segments. Every list agreed with the independent dominance
filter both with and without external competitors. The
local test kept 3,672 rows, including 1,698 extra ties
beyond the number of distinct scores per workload. Adding
external competitors left 1,978 target rows in aggregate.
These are synthetic cost triples. Replay
[the table](Data/TScan.csv) with
`lake exe TScanStudy | cmp - Research/Data/TScan.csv`.

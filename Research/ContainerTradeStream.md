# Advance a queue limit without restarting the search

Assume incoming candidates are sorted by increasing queue
weight. A query may use candidates whose queue cost is at
most its own. The directional hypothesis of
[the comparator proof](ContainerTradeOrder.md) is required
between each external competitor and the target.

[TradeStream](../RCompress/Formats/Container/TradeStream.lean)
keeps a minimum in (file,queue,availability) order plus a
cursor into the remaining candidates. For each query consume
all newly eligible records into the minimum. Stop on the first
larger queue or end of input. Then test the minimum. A target
itself can enter that same minimum for later queries if the
targets satisfy the required directional and queue order.

## Invariant and failure example

The abstract threat predicate means either the saved key is
strictly smaller or an eligible smaller candidate remains in
the suffix. `keep` preserves this predicate for any future
query with no smaller queue. `boundary` proves all remaining
weights are too large for the present query. `resolve` and
`advance` convert the invariant into the current answer and
the next state. The two lemmas have different roles. Stopping
at an ineligible head requires sorted input. Preserving the
future effects of a consumed element requires increasing limits.

The checked counterexample puts scores (0,4,0) and (0,0,0)
in that order before querying (1,1,1). The ineligible first
point would hide the second. Reuse the cursor only when both
the query direction and ordering contract hold.

## Experiment and handoff

[TStreamStudy](../TStreamStudy.lean) covers 224 combinations
of stream length, query count and deterministic seed. Its
19,544 queries agree with direct dominance against the
unfiltered history. It checks the exact residual suffix.
The scan consumed 2,936 incoming records in aggregate.
The 4,924,584 possible history pairs are the size of the
comparison domain. The direct Boolean oracle can short
circuit and need not inspect every such pair.

Replay [the table](Data/TStream.csv) with
`lake exe TStreamStudy | cmp - Research/Data/TStream.csv`.
In a port use a monotonically advancing index into a
read-only array. Each head is consumed at most once, with
at most one blocked head test per request. This excludes
sorting and storage of the candidate source.

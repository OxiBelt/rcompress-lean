# Two numbers price every incoming occupancy

## Replace a table by a threshold

A forward parser could attach a price for each possible live
occupancy to a continuation. The [one-issue gap](DirectOrder.md)
suggests a much smaller representation. Let P be the price
from closed occupancy w and R the greatest positive occupancy
saving one issue, with zero for an empty saving set. Then

    suffix cost at o = P − [o ≤ R]     for 1 ≤ o ≤ w.

The empty suffix uses (0,0). To prepend an operand with capacity
k, if R=0 the result is (P+1,k−1). Otherwise it is
(P,min(k,R)−1). The update follows by asking whether the
operand joins the incoming issue and, in either case, whether
the new occupancy receives the saving. `step` proves this
identity in [ReverseCarry](../RCompress/Algorithms/Waves/ReverseCarry.lean). `read` inducts over the suffix and
`optimal` relates the closed price to all legal partitions.

## Consequences

The state has a price through the suffix length and a threshold
strictly below w. R=0 when the price is zero. Each operand
update is a small comparison and integer adjustment. The
reference uses a right fold. A parser visiting suffix rows
backward already has the neighbour summary. A live stream with
no suffix buffering should instead keep the forward carry.
The summary currently concerns one direct width. Different
forwarding stages or nonuniform charges require a new argument.

[DBackStudy](../DBackStudy.lean) enumerates 38,227 cases over four operand values and seven
widths, checks the minimum against all partitions and compares
158,369 projections to the forward scan. 36,569 projections
save one issue. The number of distinct summaries is recorded
within each workload. Reproduce [DBack](Data/DBack.csv) with `lake exe DBackStudy | cmp - Research/Data/DBack.csv`.
